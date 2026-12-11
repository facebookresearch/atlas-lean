# Uniform Sobolev bound for moving inverse-power poles

Let $B=B(0,1)\subset\mathbb R^n$, $n\ge2$, and let $1\le p<n$. Fix $0<\alpha<(n-p)/p$. For a countable dense set $\{q_i:i\ge1\}\subset B$, consider the functions $v_i(x)=|x-q_i|^{-\alpha}$ on $B$, disregarding the value at each pole when taking norms. Then

$$
 \sup_{i\ge1}\|v_i\|_{W^{1,p}(B)}\le C(n,p,\alpha)<\infty.
$$

All norms are taken on the **fixed** unit ball, including when the centers approach its boundary. Here density means that every nonempty relatively open subset of $B$ contains a center.

## Depends on

- [Real $n$-space with the Euclidean norm](../../radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [A set is dense iff it meets every nonempty basis element](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md): use the open-ball basis of the unit ball with its relative topology.
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): translating the pole to zero takes $B$ into $B(0,2)$. The integrals of $|z|^{-\alpha p}$ and $|z|^{-(\alpha+1)p}$ over that larger ball are finite and independent of the center.
- [Lebesgue measure under an invertible affine map](../../../../Probability/distributions/continuous/multivariate-normal-distribution/gaussian-density/map-affine-equiv-volume.md) and [The Euclidean unit ball has finite volume](../../../convex-analysis-and-variations/ellipsoid-method/volume-unit-ellipsoid-lt-top.md): a ball of radius $r$ has volume proportional to $r^n$. For $0<\beta<n$, bounding $|x|^{-\beta}$ on successive dyadic annuli in $B(0,2)$ gives a geometric series with ratio $2^{-(n-\beta)}$.
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): this finiteness test applies to both $\beta=\alpha p$ and $\beta=(\alpha+1)p$.

## Expansion

Attach the single-pole weak-derivative identity across the origin from Example 1.10, (1.11), pp. 6–7, including the vanishing inner boundary term; translation and dilation then give the weak derivatives used in the fixed-ball bounds.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.2, Example 1.10, translated profiles, pp. 7–8](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=10), especially the [uniform norm estimate on p. 8](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=11); [single-pole computation, pp. 6–7](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=9). The uniform bound is an intermediate estimate in the worked proof, not a separately numbered theorem. The dyadic-annulus test is an independent verification of the required integrability.
