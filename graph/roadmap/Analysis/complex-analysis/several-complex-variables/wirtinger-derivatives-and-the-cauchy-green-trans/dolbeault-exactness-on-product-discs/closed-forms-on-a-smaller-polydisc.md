# A closed form of positive barred degree is exact on a smaller polydisc

Let $0<s_j<r_j<\infty$ for every coordinate, and let $\eta$ be a smooth $(p,q)$-form on $\Delta_r(w)$ with integers $p\ge0$, $q\ge1$ and $\bar\partial\eta=0$. On $\Delta_s(w)$ there exists a smooth $(p,q-1)$-form $\omega$ such that $\bar\partial\omega=\eta|_{\Delta_s(w)}$. The coordinate radii need not be equal.

## Depends on

- [A polydisc with permitted whole-plane factors](possibly-unbounded-polydisc.md)
- [Dolbeault complex and cohomology](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [A bounded-domain area integral solves the scalar barred equation in the interior](area-primitive-on-a-bounded-open-set.md): split off the last barred differential as $\eta=d\bar z_k\wedge\tau+\theta$, and solve for the coefficients of $\tau$ in coordinate $k$ on a disc of intermediate radius.
- [Bar Deriv Along comm](../bar-deriv-along-comm.md): after subtracting the barred derivative of the form assembled from these primitives, the residual is still closed and uses only the earlier barred differentials. Iterate down to zero barred factors.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): for a passive coordinate and fixed evaluation point in the integration disc, differentiate the smooth density, not the singular kernel. On a compact parameter neighborhood its derivatives are bounded and the planar reciprocal is integrable.

## Expansion

Attach the coefficient comparison in Exercise 4.4.14, p. 143, identifying the vanishing barred derivatives in later coordinates, and the joint parameter regularity used when assembling the smaller-polydisc primitive in Lemma 4.4.7.

## Related topics

- [The `∂̄`-Poincaré lemma on polydiscs](../../exists-cont-diff-on-bar-deriv-along-sing.md): the base theorem handles (0,1)-forms and finite concentric sup-norm balls. It is not the arbitrary-bidegree statement.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §4.4, Lemma 4.4.7, p. 143; the parameter statement following Lemma 4.4.6 on p. 141 and Exercise 4.4.14 on p. 143.
