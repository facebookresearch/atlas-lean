# Uniform Sobolev bound for moving inverse-power poles

Let $B=B(0,1)\subset\mathbb R^n$, $n\ge2$, and let $1\le p<n$. Fix $0<\alpha<(n-p)/p$. For each $q\in B$ let $v_q(x)=|x-q|^{-\alpha}$, with any value at the pole. Then

$$
 \sup_{q\in B}\|v_q\|_{W^{1,p}(B)}\le C(n,p,\alpha)<\infty.
$$

All norms are taken on the **fixed** unit ball, including when the centers approach its boundary.

## Depends on

- [Real $n$-space with the Euclidean norm](../../radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): translating the pole to zero takes $B$ into $B(0,2)$. The integrals of $|z|^{-\alpha p}$ and $|z|^{-(\alpha+1)p}$ over that larger ball are finite and independent of the center.
- [Lebesgue measure under an invertible affine map](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/map-affine-equiv-volume.md) and [The Euclidean unit ball has finite volume](../../../convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/volume-unit-ellipsoid-lt-top.md): a ball of radius $r$ has volume proportional to $r^n$. For $0<\beta<n$, bounding $|x|^{-\beta}$ on successive dyadic annuli in $B(0,2)$ gives a geometric series with ratio $2^{-(n-\beta)}$.
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): this finiteness test applies to both $\beta=\alpha p$ and $\beta=(\alpha+1)p$.
- [Vanishing inner boundary term for an inverse-power pole](vanishing-inner-boundary-term-for-an-inverse-power-pole.md)
- [Weak gradient of an inverse radial power](../../radial-sobolev-embedding/singular-radial-sobolev-profiles/weak-gradient-of-an-inverse-radial-power.md)

## Expansion


The inner boundary estimate in Example 1.10, equation (1.11), applies because $\alpha<(n-p)/p\le n-1$. Combine it with dominated convergence in the linked single-pole argument to justify the weak gradient across the origin, then spell out how translation and dilation transfer the identity to the fixed unit ball.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.2, Example 1.10, translated profiles, pp. 7–8](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=10), especially the [uniform norm estimate on p. 8](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=11); [single-pole computation, pp. 6–7](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=9). The uniform bound is an intermediate estimate in the worked proof, not a separately numbered theorem. The dyadic-annulus test is an independent verification of the required integrability.
