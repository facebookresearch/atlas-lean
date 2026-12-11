# A bounded-domain area integral solves the scalar barred equation in the interior

Let $V\subset\mathbb C$ be bounded and open with piecewise $C^1$ boundary. Let $g$ on $\overline V$ be the restriction of a smooth complex-valued function on a neighborhood of $\overline V$. With ordinary planar area $dA$, put

$$u(z)=\frac1\pi\int_V\frac{g(\zeta)}{z-\zeta}\,dA(\zeta)\qquad (z\in V).$$

Then $u$ is smooth on $V$ and $\partial u/\partial\bar z=g$ there. No smoothness of the zero extension of $g$ across the boundary is assumed, and no boundary value for $u$ is prescribed.

## Depends on

- [Bar Deriv Along](../bar-deriv-along.md)
- [Cauchy Green Transform](../../../cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/cauchy-green-transform.md): the displayed integral is the whole-plane integral of the density set to zero outside $V$; this identifies the formula, not the regularity of the extension.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): integrate the complex-valued density on the bounded region against ordinary planar area.

## Proof depends on

- [Locally Integrable cauchy Green Kernel](../../../cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/locally-integrable-cauchy-green-kernel.md): the planar reciprocal is locally integrable at the evaluation point.
- [Green's theorem](../../../../real-functions/multivariable-calculus/greens-theorem.md): apply the planar boundary integral identity on the punctured region, by pieces with the induced orientations, to trade the singular derivative for the logarithmic kernel.

## Expansion

Attach the logarithmic boundary and volume identity, conjugated Cauchy–Pompeiu step, and interior smoothness induction in Lemma 4.4.6, pp. 141–142.

## Related topics

- [The Cauchy–Green transform solves the `∂̄`-equation](../../../cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/bar-deriv-cauchy-green-transform.md): the whole-plane formula on main requires compactly supported C¹ data, unlike the restriction of a smooth function integrated over this bounded open set.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §4.4, Lemma 4.4.6 and proof, pp. 141–142; the planar area convention is $d\zeta\wedge d\bar\zeta=-2i\,dA$.
