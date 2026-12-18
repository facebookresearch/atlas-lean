# Integration in one coordinate gives a smooth primitive

Let $g$ be compatible, smooth, compactly supported $(0,1)$-data on $\mathbb C^n$, $n\ge1$. Write $z=(z_1,z')$. With planar area measure $dA=dx\,dy$, set

$$u(z_1,z')=\frac1\pi\int_{\mathbb C}\frac{g_1(\zeta,z')}{z_1-\zeta}\,dA(\zeta).$$

This defines a smooth function on $\mathbb C^n$ satisfying all $n$ equations $\partial u/\partial\bar z_k=g_k$. The normalization is equivalently $(2\pi i)^{-1}\int g_1(\zeta,z')(\zeta-z_1)^{-1}\,d\zeta\wedge d\bar\zeta$. The integration is in one complex coordinate only. For $n=1$ there is just the first equation: the same integral still solves it, but the solution need not have compact support.

## Depends on

- [Compatible compactly supported data for the scalar ∂̄ equation](compatible-compactly-supported-data.md)
- [Cauchy Green Transform](../../../cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/cauchy-green-transform.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Locally Integrable cauchy Green Kernel](../../../cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/locally-integrable-cauchy-green-kernel.md): the planar reciprocal singularity is locally integrable.
- [Smooth dependence of the Cauchy–Green transform on parameters](../../wirtinger-derivatives-and-the-cauchy-green-trans/cont-diff-on-cauchy-green-transform-para.md): the projection of the compact coefficient support to the integration plane controls all slices, so the parameterized transform is smooth.
- [The parameterised transform solves the `∂̄`-equation](../../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-cauchy-green-transform-param.md): the transform in the first coordinate recovers the first coefficient upon applying the first barred derivative.
- [Wirtinger derivatives under the parameterised transform](../../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-cauchy-green-transform-p.md): pass each transverse barred derivative through the translated integral, where the denominator is fixed; compatibility replaces it by the first barred derivative of $g_k$.
- [The Cauchy–Pompeiu formula](../../../cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/cauchy-green-transform-bar-deriv.md): apply the one-variable formula to each compactly supported slice of $g_k$ to recover that coefficient.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §4.2, Theorem 4.2.1, p. 132, the two forms of its integral and the component calculation on p. 133, and the paragraph following Figure 4.2 on p. 134, which explicitly notes that the solution formula still works in one variable; the justification for differentiating under the translated integral used on p. 133 is posed as an exercise in Exercise 4.2.2, p. 134.
