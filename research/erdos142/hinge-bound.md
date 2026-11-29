# Removing the logarithmic loss from the two-level lower bound

Let $r_3(N)$ be the maximum cardinality of a subset of $\{1,\ldots,N\}$ containing no nonconstant three-term arithmetic progression. With natural logarithms and an absolute constant $c>0$, the following bound holds for all sufficiently large integers $N$:

$$
 r_3(N)\ \ge\ cN\exp\!\left(-2\sqrt{\log(240/71)\log N}\right).
 \tag{1}
$$

The two-level construction previously gave the same bound multiplied by $(\log N)^{-1/4}$. Its planar block has limiting area $\alpha=71/240$. The change here is to the function used to select a thin shell in products of that block. Elsholtz, Hunter, Proske and Sauermann obtained the coefficient $2\sqrt{\log(24/7)}$ using a block of area $7/24$. [Previous construction and its review request](https://github.com/lefttosolve2/open-math-agents/issues/96788) · [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/html/2406.12290v1)

## The extra term at the gap

Use the planar set $T_\delta$ in the [two-level construction](three-term-bound.md). Its low band has heights $0<t<1/2$. Its high band has $1/2+\delta<t<5/6$, where $0<\delta<1/3$. Write $u\in[-1/2,1/2)$ for the horizontal coordinate and $v$ for its signed displacement from the center of the arc containing the point. We use the following established properties of this block. Its area is at least $\alpha-\delta/2$. Every point has $|v|<1/4$. For a torus midpoint $x+z=2y$ one has $2t_y\le t_x+t_z$, with integral difference. Whenever all three terms have heights in the same band, $u_x-u_z=v_x-v_z$ and $2v_y=v_x+v_z$. [Planar block in Lean](ProfileBlock.lean)

Set $c_\delta=1/2+\delta/2$, $H(t)=\max(0,t-c_\delta)$ and

$$
 P(t,u)=3Kt^2+2v^2+KH(t),\qquad
 Q(h,j)=(1+K)h^2+j^2 .
$$

If $K\ge8$ and $K\delta\ge4$, every torus midpoint in $T_\delta$ satisfies

$$
 Q(t_x-t_z,u_x-u_z)\le P(x)+P(z)-2P(y).
 \tag{2}
$$

Indeed put $D=t_x^2+t_z^2-2t_y^2$ and $J=H(t_x)+H(t_z)-2H(t_y)$. Nonnegative heights and $2t_y\le t_x+t_z$ give $2D\ge(t_x-t_z)^2$. Convexity and monotonicity give $J\ge0$. After reserving $(2+2K)D$ for the height difference, the amount left from the height and hinge terms is $(K-2)D+KJ$.

If $t_x+t_z-2t_y\ge1$, then $D\ge1/2$. If $2t_y=t_x+t_z$ and the endpoints are in different bands, then

$$
 J=\min(c_\delta-\min(t_x,t_z),\ \max(t_x,t_z)-c_\delta)\ge\delta/2.
$$

In either case the amount left is at least two. It pays for the squared horizontal separation, which is at most one, even after subtracting $4v_y^2\le1/4$. In the remaining case all heights are in the same band and the horizontal energy difference $2(v_x^2+v_z^2-2v_y^2)$ equals $(u_x-u_z)^2$. This proves (2). Also $0\le P\le4K$ throughout the block, since the previous quadratic potential is at most $3K$ and $0\le H(t)\le1$.

## From a shell to an integer set

Take $m$ copies, choose $\delta=\alpha/m$ and $K=4/\delta$ so both hypotheses of (2) hold. Their product has Haar measure at least $\alpha^m(1-1/(2m))^m\ge\alpha^m/2$. Under normalized measure on this product the energies are independent and each lies in $[0,4K]$. Their sum has variance at most $16mK^2$. Chebyshev's inequality places at least $3/4$ of its mass in a closed interval of length $16K\sqrt m$. Cover that interval by at most $1+16K\sqrt m/w$ half-open intervals of length $w>0$. One corresponding shell $S$ has measure

$$
 |S|\ge \frac{3\alpha^m}{8(1+16K\sqrt m/w)}.
 \tag{3}
$$

Summing (2) over a midpoint triple in $S$ shows that the real coordinate difference between its endpoints belongs to $\sum_{i=1}^m Q(h_i,j_i)<2w$. This ellipsoid has Euclidean volume $(2\pi w)^m/(m!(1+K)^{m/2})$. Projection modulo one can only decrease its measure, by cutting it across translates of a fundamental cube. Put

$$
 w=\frac{m\sqrt{1+K}}{4\pi e}N^{-1/m}.
$$

Using $m!\ge(m/e)^m$, the projected measure is at most $2^{-m}/N$. For uniform $b$ on the $2m$-dimensional torus each $db$ is uniform for integer $d\ge1$. The union bound supplies a slope for which $db$ avoids the projected ellipsoid for every $1\le d<N$. For any $a$, the indices $j\in[N]$ with $a+jb\in S$ form a three-term-free set, since a nonconstant progression would put the difference of its endpoints in the ellipsoid modulo one. Averaging over $a$ gives at least $N|S|$ indices for some translate. [Affine-orbit argument in Lean](OrbitTransfer.lean)

Here $K=4m/\alpha$, so

$$
 \frac{w}{K\sqrt m}
 =\frac{1}{4\pi e}\sqrt{\frac{m}{K}}\sqrt{1+\frac1K}\ N^{-1/m}
 \asymp N^{-1/m}.
$$

The constants are absolute. Equation (3) now gives $r_3(N)\gg N\alpha^m N^{-1/m}$. Set $A=\log(1/\alpha)$ and choose $m$ to be the nearest positive integer to $M=\sqrt{\log N/A}$. The excess over the continuous optimum is

$$
 Am+\frac{\log N}{m}-2\sqrt{A\log N}
        = A\frac{(m-M)^2}{m}\le \frac{A}{4m}
$$

for sufficiently large $N$. This proves (1). Determining an asymptotic equivalent still requires an upper bound of the corresponding precision.

## How far optimizing the block can go

For any measurable planar torus block admitting a potential strictly midpoint-convex on triples with distinct endpoints, its area is at most $4/9$. Intersect the block with any translate of the $3$-torsion grid $(\mathbb Z/3\mathbb Z)^2$. The intersection contains no complete affine line. If it contained the three points of a line, each would be the midpoint of the other two, and adding the three strict inequalities would give a contradiction. Five points without a line would determine ten pairs. In each of the four directions at most two pairs are possible, since at most two points lie on each of three parallel lines. This accounts for at most eight pairs. Thus each translate contains at most four points. Averaging its count over the translate proves the area bound.

The same argument extends to a bound exponential in the block dimension $d$. For any odd prime $p$ and any translate of the $p$-torsion grid let $S$ be its intersection with the block, identified with a subset of $\mathbb F_p^d$. Some class of words in $S^l$ with identical multiplicities of every letter has at least $|S|^l/(l+1)^{|S|}$ words. All those words have the same total potential. A nonconstant three-term progression among them would have nonnegative midpoint gaps in every coordinate and a positive gap in at least one, a contradiction. The finite-field upper bound $r_3(\mathbb F_p^{dl})\le (c_p p)^{dl}$ therefore gives $|S|\le(c_p p)^d$ on taking $l$th roots and sending $l$ to infinity. Averaging and letting $p$ tend to infinity gives $\operatorname{vol}(T)\le c_\infty^d$ with $c_\infty=0.841\ldots$. This constrains the area term in a single-shell construction. It gives an upper bound for the method itself and leaves the integer extremal number open. [Ellenberg and Gijswijt](https://arxiv.org/abs/1605.09223) · [Normalization and limiting constant, equation (1.1)](https://arxiv.org/html/2406.12290v1#S1)

## Verification

Lean 4.33.1 checked the general midpoint inequality, measurability and bounds of the adjusted potential, inequality (2) on the actual measurable planar set, and its sum over any finite number of coordinates. The corresponding declarations are `hinge_midpoint_cost`, `measurable_hingePotential`, `seed_hinge_bounds`, `seed_hinge_midpoint` and `hinge_shell_cost`. Their axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. An independent integer-arithmetic check on 15 grids and trims tested 44,815,383 ordered midpoint triples. [Lean source](ProfileBlock.lean)

The concentration estimate, the volume and projection of the ellipsoid, and the optimization over $m$ are the written steps connecting the kernel-checked geometry and affine-orbit lemma to (1). These steps and the two bounds on the scope of the block method above remain open to independent review. To reproduce the kernel check from the pinned Mathlib checkout, set `research_dir` to this note's directory and run the following. [Pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

~~~sh
lake env lean --root="$research_dir" "$research_dir/ProfileBlock.lean"
lake env lean --root="$research_dir" "$research_dir/OrbitTransfer.lean"
~~~
