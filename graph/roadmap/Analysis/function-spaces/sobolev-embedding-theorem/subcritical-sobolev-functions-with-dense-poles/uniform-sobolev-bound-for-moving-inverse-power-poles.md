# Uniform Sobolev bound for moving inverse-power poles

Let $B=B(0,1)\subset\mathbb R^n$, $n\ge2$, and let $1\le p<n$. Fix $0<\alpha<(n-p)/p$. For a countable dense set $\{q_i:i\ge1\}\subset B$, consider the functions $v_i(x)=|x-q_i|^{-\alpha}$ on $B$, disregarding the value at each pole when taking norms. Then

$$
 \sup_{i\ge1}\|v_i\|_{W^{1,p}(B)}\le C(n,p,\alpha)<\infty.
$$

All norms are taken on the **fixed** unit ball, including when the centers approach its boundary. Here density means that every nonempty relatively open subset of $B$ contains a center.

## Depends on

- [Real $n$-space with the Euclidean norm](../../radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): translating the pole to zero takes $B$ into $B(0,2)$. The integrals of $|z|^{-\alpha p}$ and $|z|^{-(\alpha+1)p}$ over that larger ball are finite and independent of the center.

## Expansion

Attach the weak-derivative computation and radial power integrability tests from Kinnunen, Example 1.10, pp. 6–7, used before summing the translated terms.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.2, Example 1.10, translated profiles, pp. 7–8](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=10), especially the [uniform norm estimate on p. 8](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=11); [single-pole computation, pp. 6–7](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=9).
