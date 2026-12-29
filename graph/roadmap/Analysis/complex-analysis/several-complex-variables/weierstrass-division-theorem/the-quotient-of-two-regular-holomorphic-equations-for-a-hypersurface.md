# The quotient of two regular holomorphic equations for a hypersurface

Suppose two local holomorphic equations $g_i$ and $g_j$ define the same complex hypersurface $M$ on the overlap $W$ of their neighborhoods in $\mathbb C^n$. Thus each vanishes precisely on $M\cap W$, and its complex differential is nonzero at every point of $W$. The quotient $g_i/g_j$, initially defined on $W\setminus M$, extends to a nowhere-zero holomorphic function $h$ on $W$. In particular, $g_i=h g_j$ even at the common zeros. This concerns the overlap; it does not assert the existence of one defining equation on the whole ambient domain.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the nonzero differentials of the defining equations are complex-linear maps to the scalar field.
- [Holomorphic Germs At](../rings-of-convergent-power-series/holomorphic-germs-at.md): near a common zero the equations and their quotient are compared as germs. A nowhere-zero holomorphic function has a holomorphic reciprocal.

## Proof depends on

- [Weierstrass preparation theorem, existence](../weierstrass-preparation-theorem/exists-weierstrass-preparation.md): at a common zero translate the point to the origin. Choose a coordinate $w$ with a nonzero partial derivative of $g_j$; then its restriction to the $w$-axis has order one. Preparation gives $g_j=v(w-\alpha(z'))$ with $v$ a unit and $\alpha$ holomorphic and zero at the parameter origin. Shrink the product neighborhood so this graph lies inside the $w$-disc.
- [Weierstrass division theorem, existence](exists-weierstrass-division.md): divide the germ of $g_i$ by $g_j$ in the same coordinate. The order is one, so the remainder is independent of $w$: $g_i=qg_j+b(z')$. Substituting $w=\alpha(z')$ makes both equations zero for every nearby $z'$, hence $b=0$. The holomorphic germ $q$ equals the quotient off the graph.
- [Is Unit iff eval At Zero ne zero](../rings-of-convergent-power-series/is-unit-iff-eval-at-zero-ne-zero.md): at the common zero, differentiating $g_i=qg_j$ gives $dg_i=q\,dg_j$. If $q$ vanished there then $dg_i$ would be zero. Thus $q$ is a unit and has a nowhere-zero representative after shrinking.
- [The complement of the zero set is dense](../zero-sets-of-holomorphic-functions/subset-closure-set-of-ne-zero.md): the complement of the zero set of $g_j$ is dense locally: near a zero the nonzero differential rules out identical vanishing. Two continuous local extensions that equal $g_i/g_j$ on that dense set agree everywhere on their overlap.
- [Holomorphic coefficient sheaf condition](../../../../AlgebraicGeometry/hodge-theory/harmonic-bundles-and-nonabelian-hodge-theory/harmonic-holomorphic-modules/holomorphic-coefficient-sheaf-condition.md): glue those agreeing local holomorphic functions with the ordinary quotient away from the zeros. Each local representative is nowhere zero, so the glued function is as well.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=155), v4.5 (December 9, 2026), §4.6, construction of the multiplicative Cousin data before Proposition 4.6.8, printed pp. 154–155. The proof that these overlap ratios are holomorphic and nowhere zero is posed as an exercise in Exercise 4.6.4, p. 155, and the construction uses this fact to obtain the global equation. The local verification above uses Weierstrass preparation and division (Theorems 6.2.3 and 6.2.5, pp. 170–172 and 175).
