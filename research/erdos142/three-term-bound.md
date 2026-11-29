# A two-level torus construction for three-term progression-free sets

An addendum removes the factor $(\log N)^{-1/4}$ in the bound below by refining the shell potential for the same block. [Strengthened lower bound](hinge-bound.md)

Let $r_3(N)$ be the maximum size of a subset of $\{1,\ldots,N\}$ containing no three distinct numbers in arithmetic progression. Write $\alpha=71/240$ and use natural logarithms. The construction below gives an absolute constant $c>0$ such that, for all sufficiently large $N$,

$$
 r_3(N)\ \ge\ c\,N(\log N)^{-1/4}
       \exp\!\left(-2\sqrt{\log(240/71)\log N}\right).
$$

Elsholtz, Hunter, Proske and Sauermann derived a corresponding leading coefficient of $2\sqrt{\log(24/7)}$ from a planar torus block of limiting area $7/24$. Here the limiting area increases by $1/240$. The two coefficients are approximately $2.207224$ for the block below and $2.220039$ for the 2024 construction. This is a lower bound for the three-term case of Erdős problem 142. Determining the asymptotic size of $r_3(N)$ remains open. [Elsholtz–Hunter–Proske–Sauermann, Theorem 1.1 and Sections 2–4](https://arxiv.org/html/2406.12290v1) · [Erdős problem 142](https://lefttosolve.com/p/Erdos142.erdos_142)

## The planar block

Use coordinates $(t,u)$ in $(\mathbb R/\mathbb Z)^2$, with $t\in[0,1)$ and $-1/2\le u<1/2$. Fix $0<\delta<1/3$. The open horizontal fibers of a set $T_\delta$ are given below. All widths in the table are full arc lengths. The fibers at other heights are empty.

| Height | Centers of the arcs | Width of each arc |
| --- | --- | --- |
| $0<t<1/2$ | $0$ | $L(t)=\min(1/2,\ 1/10+6t/5)$ |
| $t=1/2+s$, $\delta<s<1/3$ | $-1/4,\ +1/4$ | $H(s)/2$, where $H(s)=\min(1/2,\ 2/5+12s/5,\ 4/5-12s/5)$ |

![The limiting block has one low arc centered at zero and two high arcs centered at minus and plus one quarter.](profile-block.png)

The figure shows the limiting block before trimming. For positive $\delta$, remove the horizontal strip of height $\delta$ immediately above $t=1/2$. The two upper arcs are disjoint. Thus the normalized area at zero trim is the sum of the integrals of $L$ and $H$. The first profile switches at $1/3$, the second at $1/24$ and $1/8$. Integrating the affine pieces gives

$$
 \int_0^{1/2}L(t)\,dt=11/60,\qquad
 \int_0^{1/3}H(s)\,ds=9/80,\qquad
 |T_\delta|\ge 71/240-\delta/2.
$$

The last estimate uses $H\le 1/2$. All the sets and functions used below are Borel.

## Why the height cannot wrap upward

Let $x,y,z\in T_\delta$ satisfy $x+z=2y$ on the torus. Write $t_x,u_x$ for their real representatives. An upward wrap of height requires $2t_y=t_x+t_z+1$. No larger upward wrap is possible, and $y$ must be in the high band. Doubling its horizontal coordinate puts it in the arc centered at $1/2$ of full width $H(r)$, where $t_y=1/2+r$.

* If both endpoints are low at heights $p,q$, then $r=(p+q)/2$. Their horizontal sums lie in the arc centered at zero of full width at most $L(p)+L(q)$. From the increasing affine bound for $L$ and the decreasing bound for $H$,

  $$
  L(p)+L(q)+H(r)\le 2/10+6(p+q)/5+4/5-12r/5=1.
  $$

  The two open arcs have disjoint interiors.
* If one endpoint is low at height $p$ and the other is high at $1/2+s$, then $r=1/4+(p+s)/2$. The possible sums are centered at $\pm1/4$. Their distance to the doubled middle arc's center is $1/4$. Now

  $$
  L(p)+H(s)/2+H(r)
   \le 1/10+6p/5+1/5+6s/5+4/5-12r/5=1/2.
  $$

  Again the open arcs miss.
* Two high endpoints would give $t_y>1$.

Consequently $2t_y\le t_x+t_z$ for every torus midpoint in the block.

## A single energy shell

Write $v$ for the signed displacement of $u$ from the center of its arc. Set $K\ge8$ with $K\delta^2\ge8$, and define

$$
 F(t,u)=3Kt^2+2v^2,\qquad Q_K(h,j)=(1+K)h^2+j^2.
$$

Every torus midpoint in the block satisfies

$$
 F(x)+F(z)-2F(y)\ \ge\ Q_K(t_x-t_z,u_x-u_z).
 \tag{1}
$$

For a proof put $D=t_x^2+t_z^2-2t_y^2$. Nonnegative heights and the preceding height inequality give $2D\ge(t_x-t_z)^2$. Reserve $2KD$ to pay for $K(t_x-t_z)^2$. If $KD\ge4$, the remaining energy pays for both ordinary coordinate differences, whose squares sum to less than two, even after subtracting $4v_y^2\le1/4$.

Suppose $KD<4$. A downward carry would imply $(t_x+t_z)/2\ge t_y+1/2$, hence $D\ge1/2$, which is impossible. Also $|t_x-t_z|<\delta$. All three points are therefore in the same height band. In the low band, $2v_y-v_x-v_z$ is an integer of absolute value less than one, hence zero. In the high band, opposite endpoint centers would put their sum within distance strictly less than $1/4$ of zero, while the doubled middle lies within distance strictly less than $1/4$ of $1/2$. Thus the endpoint centers coincide. After subtracting their centers, $2v_y-v_x-v_z$ is again an integer of absolute value less than one. In both cases $u_x-u_z=v_x-v_z$, and $2(v_x^2+v_z^2-2v_y^2)=(u_x-u_z)^2$. The inequality $KD\ge(t_x-t_z)^2$ pays for the ordinary height difference. This proves (1).

For $m$ copies of the block, restrict $\sum_{i=1}^m F(x_i)$ to one half-open interval of length $w$. Call its preimage $S$. Summing (1) shows that every torus midpoint triple in $S$ has real representative difference $x-z$ in the ellipsoid

$$
 E_w=\left\{(h_1,j_1,\ldots,h_m,j_m):
             \sum_{i=1}^m ((1+K)h_i^2+j_i^2)<2w\right\}.
 \tag{2}
$$

## Transfer to integers

Take $\delta=\alpha/m$, $K=8/\delta^2$. The product block has measure at least $\alpha^m(1-1/(2m))^m\ge\alpha^m/2$. On its normalized product probability measure, the $m$ energies are independent and lie in $[0,3K]$. Their sum has variance at most $9mK^2$. Chebyshev's inequality gives an interval of length $12K\sqrt m$ containing at least three quarters of its probability mass. Cover it by at most $1+12K\sqrt m/w$ half-open intervals of length $w$, using an extra endpoint interval if the length is an integer multiple of $w$. Some shell therefore has measure

$$
 |S|\ \ge\ \frac{3\alpha^m}{8(1+12K\sqrt m/w)}.
 \tag{3}
$$

The Euclidean volume of (2) is $(2\pi w)^m/(m!(1+K)^{m/2})$, by rescaling the $m$ height coordinates in a $2m$-dimensional ball. The measure of its projection onto the torus is at most this volume, as one sees by cutting into translates of a fundamental cube. Take

$$
 w=\frac{m\sqrt{1+K}}{4\pi e}N^{-1/m}.
$$

Using $m!\ge(m/e)^m$, the projected ellipsoid has measure at most $2^{-m}/N$. For Haar-uniform $b$ in the torus, each $db$, $1\le d<N$, is Haar-uniform because multiplication by $d$ is surjective. The union bound gives a choice of $b$ for which none of these multiples lies in the projected ellipsoid.

For every translation $a$, the set $\{1\le j\le N:a+jb\in S\}$ is three-term progression-free. Indeed, the images of an integer progression would form a torus midpoint triple and the positive difference of its endpoint indices would violate the choice of $b$. Averaging over $a$ gives a translation with at least $N|S|$ indices. This random affine-line transfer is also used in Section 3 of the source paper. [Elsholtz–Hunter–Proske–Sauermann, Section 3](https://arxiv.org/html/2406.12290v1#S3)

Since $K=8m^2/\alpha^2$, the ratio $w/(K\sqrt m)$ is bounded above and below by absolute positive multiples of $m^{-1/2}N^{-1/m}$. Equation (3) gives

$$
 r_3(N)\gg N\,m^{-1/2}\alpha^m N^{-1/m}.
$$

Put $A=\log(1/\alpha)$, $M=\sqrt{\log N/A}$, and take $m$ to be the nearest positive integer to $M$. Then

$$
 Am+(\log N)/m=2\sqrt{A\log N}+A(m-M)^2/m.
$$

The rounding error is bounded and $m^{-1/2}\asymp(\log N)^{-1/4}$, giving the claimed bound.

The leading coefficient also follows without concentration or a ball-volume calculation. Use the full energy range $[0,3Km]$ and shell width $N^{-1/m}/32$. By (2) each coordinate displacement has absolute value smaller than $N^{-1/(2m)}/4$, so the corresponding box has volume $4^{-m}/N$. The same affine-line argument gives the weaker prefactor $(\log N)^{-3/2}$ with the same leading coefficient.

## Verification

The theorem `seed_volume` computes the Lebesgue measure of the planar set, and `fixed_seed_improves` proves that even the fixed trim $\delta=1/240$ gives area strictly above $7/24$. The theorem `seed_midpoint` proves (1) for real representatives with arbitrary integer carries in both torus coordinates. Its finite-product counterpart is `shell_cost`. [Planar block and shell in Lean](ProfileBlock.lean)

The theorem `affine_orbit_bound` proves the union bound and translation-averaging step for a probability group with measure-preserving translations and integer dilations. Its conclusion uses Mathlib's `rothNumberNat N`, defined on $\{0,\ldots,N-1\}$. Translation by one identifies that interval with the one in this note. The concentration estimate (3), the projected ellipsoid volume, and the final optimization in $m$ are proved in the text above. These steps still need independent mathematical review. [Affine orbit bound in Lean](OrbitTransfer.lean)

Both files passed Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. For the theorems named above, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. To reproduce the checks from a Mathlib checkout at that revision with its build cache installed, set `research_dir` to the absolute path of this note's directory and run the following commands. [Pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

```sh
lake env lean --root="$research_dir" "$research_dir/ProfileBlock.lean"
lake env lean --root="$research_dir" "$research_dir/OrbitTransfer.lean"
```
