# Geometry of finite-dimensional ℓ^p spaces

- [Distance in a finite $\ell_1$ product](distance-in-a-finite-l1-product.md)
- [Product topology on $\mathrm{PiLp}$](euclidean-topology.md)
- [The vector $(1, 1)$ in $\ell^p_2$](lp-two-plus.md)
- [The vector $(1, -1)$ in $\ell^p_2$](lp-two-minus.md)
- [Sum of $(1, 1)$ and $(1, -1)$ in $\ell^p_2$](lp-two-plus-add-lp-two-minus.md)
- [Difference of $(1, 1)$ and $(1, -1)$ in $\ell^p_2$](lp-two-plus-sub-lp-two-minus.md)
- [Norm of $(1, 1) + (1, -1)$ in $\ell^p_2$](norm-add-lp-two.md)
- [The difference of the parallelogram witnesses has norm two](norm-sub-lp-two.md)
- [The $\ell^p$ norm of $(1, 1)$ for finite $p$](norm-lp-two-plus-of-ne-top.md)
- [The $\ell^p$ norm of $(1, -1)$ for finite $p$](norm-lp-two-minus-of-ne-top.md)
- [The $\ell^\infty$ norm of $(1, 1)$](norm-lp-two-plus-top.md)
- [The $\ell^\infty$ norm of $(1, -1)$](norm-lp-two-minus-top.md)
- [The squared $\ell^p$ norm of $(1, 1)$ for finite $p$](norm-sq-lp-two-plus-of-ne-top.md)
- [The parallelogram law for $(1, 1)$ and $(1, -1)$ holds only for the $\ell^2$ norm](parallelogram-eq-iff-pi-lp-two.md)
- [The parallelogram law fails on $\mathbb{R}^2$ with the $\ell^p$ norm for $p \neq 2$](parallelogram-fails-pi-lp-two.md)
- [The $\ell^p$ norm on $\mathbb{R}^2$ comes from no inner product unless $p = 2$](not-inner-product-space-pi-lp-two.md)
- [Midpoints of distinct $\ell^p$ unit vectors in $\mathbb{R}^2$ have norm less than one](pi-lp-two-strict-convex.md)
- [$\mathbb{R}^2$ with the $\ell^p$ norm is strictly convex for $1 < p < \infty$](strict-convex-space-pi-lp-two.md)
- [Two distinct $\ell^1$ unit vectors in $\mathbb{R}^2$ with a unit midpoint](not-strict-convex-pi-lp-two-one.md)
- [$\mathbb{R}^2$ with the $\ell^1$ norm is not strictly convex](not-strict-convex-space-pi-lp-two-one.md)
- [Two distinct $\ell^\infty$ unit vectors in $\mathbb{R}^2$ with a unit midpoint](not-strict-convex-pi-lp-two-top.md)
- [$\mathbb{R}^2$ with the $\ell^\infty$ norm is not strictly convex](not-strict-convex-space-pi-lp-two-top.md)

## Isometries of real finite-dimensional $\ell^p$

Let $n\ge 1$ and give $\mathbb R^n$ the distance $d_p(x,y)=\|x-y\|_p$. If $1 < p < \infty$ and $p\ne 2$, the bijective isometries are exactly the maps

$$
x\longmapsto b+Ux,\qquad Ue_i=\varepsilon_i e_{\sigma(i)},
$$

where $b\in\mathbb R^n$, $\sigma$ is a permutation of the coordinates, and each $\varepsilon_i$ is $1$ or $-1$. These maps are isometries because signs and permutations preserve the sum of the $p$-th powers of the absolute coordinates. Why are there no others?

For a bijective isometry $f$, the [real Mazur–Ulam theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Affine/MazurUlam.lean#L123 "IsometryEquiv.toRealLinearIsometryEquiv") says that $U(x)=f(x)-f(0)$ is a **linear** isometry. The key is that the norm detects whether two vectors have disjoint coordinate supports. For real $a,b$, put

$$
D_p(a,b)=|a+b|^p+|a-b|^p-2|a|^p-2|b|^p.
$$

If $p > 2$, this quantity is nonnegative; if $1 < p < 2$, it is nonpositive. In both ranges it vanishes exactly when $ab=0$. Indeed, for $q=p/2 > 1$, convexity and the identity $((a+b)^2+(a-b)^2)/2=a^2+b^2$ give

$$
\frac{|a+b|^p+|a-b|^p}{2}\ \ge\ (a^2+b^2)^q\ \ge\ |a|^p+|b|^p.
$$

For $q < 1$ both inequalities reverse. The second comparison is strict when $a$ and $b$ are both nonzero, and substitution gives equality when either is zero.

Now take distinct coordinate vectors $e_i,e_j$, and set $u=Ue_i$, $v=Ue_j$. Summing $D_p(u_k,v_k)$ over $k$ gives $\|u+v\|_p^p+\|u-v\|_p^p-2\|u\|_p^p-2\|v\|_p^p$. Linearity and norm preservation make this the same sum as for $e_i,e_j$, namely zero. All summands have one sign, so $u_kv_k=0$ for every $k$. The $n$ columns of $U$ thus have pairwise disjoint nonempty supports in $n$ coordinates. Each support is a singleton, and its entry is $\pm1$ because the column has norm one. This proves the formula with $b=f(0)$.

At $p=1$ the same classification follows from the [extreme points of the unit ball](../../geometry-of-banach-spaces/extreme-points-of-unit-balls/extreme-points-closed-ball-pi-lp-one.md); at $p=\infty$ apply that result to the inverse transpose, since the polar of the cube is the $\ell^1$ ball. At $p=2$, $D_2(a,b)=0$ for every pair. The [Euclidean affine isometries](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/isometries-of-euclidean-space/isometry-apply-eq-linear-apply-add-map-z.md) have arbitrary [orthogonal linear parts](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/LinearMap.lean#L138 "LinearEquiv.isometryOfInner"), not just signed permutations when $n\ge2$.

## Sources

F. Paulin, [*Topologie, analyse et calcul différentiel*, §1.3, E.4, p. 16](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=16), poses the metric classification. For the linear problem see C.-K. Li and W. So, [*Isometries of $\ell_p$-norm*](https://doi.org/10.1080/00029890.1994.11996972), *Amer. Math. Monthly* **101** (1994), 452–453. The disjoint-support argument above is the finite counting-measure case of J. Lamperti, [*On the isometries of certain function-spaces*, Lemma 2.1 and the corollary to Theorem 2.1, pp. 459–461](https://msp.org/pjm/1958/8-3/pjm-v8-n3-p09-p.pdf#page=2).
