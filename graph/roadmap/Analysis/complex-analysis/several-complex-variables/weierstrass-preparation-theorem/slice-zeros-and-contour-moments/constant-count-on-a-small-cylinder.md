# A vertical zero count on one disc for all nearby parameters

Let $f$ be holomorphic on a neighborhood of $(0,0)$ in $\mathbb C^{n-1}\times\mathbb C$ and suppose $w\mapsto f(0,w)$ has finite order $k\ge1$ at $0$. There are a polydisc $V'$ about $0$ and a disc $D$ centered at $0$, with $V'\times\overline D$ inside that neighborhood, such that $f(z',\xi)\ne0$ on $V'\times\partial D$. For every $z'\in V'$, the slice has exactly $k$ zeros in $D$, counted with multiplicity. In particular the count on this **fixed** disc is given throughout $V'$ by

$$k=\frac{1}{2\pi i}\int_{\partial D}\frac{\partial_w f(z',\xi)}{f(z',\xi)}\,d\xi,$$

where the circle is oriented counterclockwise.

## Depends on

- [Geometrically distinct zeros on a vertical slice](zeros-on-a-vertical-slice.md)
- [Multiplicity of a root of $f = w$](../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): multiplicity as a zero of the one-variable slice.
- [Open unit disc](../../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): $D=a+r\mathbb D$ with $r>0$; a polydisc is a Cartesian product of such discs.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [A holomorphic function not identically zero has finitely many zeros in a disc](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/finite-zeros-in-ball-of-not-identically.md): shrink the initial circle around the finite-order zero to avoid other zeros.
- [Argument principle on a closed disc](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/argument-principle-closed-ball-general.md): the contour integral counts the zeros of each holomorphic slice, with no poles inside.

## Expansion

Attach the continuity in the parameter of the logarithmic-derivative integral on a common zero-free boundary and constancy of its integer value on the connected parameter polydisc, used on pp. 170–171.

## Related topics

- [Root bound](../../analytic-nullstellensatz/eventually-norm-lt-of-eval-spec-at-eq-ze.md): this concerns location of roots of an already prepared polynomial, not the contour computation for the original holomorphic slices.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.2, Theorem 6.2.3, p. 170 (common disc), and the count in its proof across pp. 170–171; Appendix B, Theorem B.25, p. 212.
