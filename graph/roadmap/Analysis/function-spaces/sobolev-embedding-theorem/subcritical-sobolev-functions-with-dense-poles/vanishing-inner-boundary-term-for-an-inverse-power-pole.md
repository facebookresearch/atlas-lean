# Vanishing inner boundary term for an inverse-power pole

**Lemma (Kinnunen, §1.2, Example 1.10, equation (1.11), pp. 6–7).** Let $B(0,r)$ denote the open Euclidean ball of radius $r$ about the origin in $\mathbb R^n$, where $n\ge 2$. Fix $0<\alpha<n-1$, a smooth function $\varphi$ with compact support in $B(0,1)$, and a coordinate $j\in\{1,\ldots,n\}$. For $0<\varepsilon<1$, let $\nu(x)=-x/\varepsilon$ be the outward unit normal of the annulus $\{x:\varepsilon<|x|<1\}$ on its inner sphere $\partial B(0,\varepsilon)$, and let $\nu_j$ denote its $j$th coordinate. Write $dS$ for surface measure and $\omega_{n-1}$ for the surface area of the unit sphere. Then

$$
\left|\int_{\partial B(0,\varepsilon)} |x|^{-\alpha}\varphi(x)\nu_j(x)\,dS(x)\right|
\le \omega_{n-1}\|\varphi\|_{L^\infty(B(0,1))}\,\varepsilon^{n-1-\alpha}.
$$

In particular, the boundary integral tends to zero as $\varepsilon\downarrow0$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof

On the inner sphere, $|x|^{-\alpha}=\varepsilon^{-\alpha}$ and $|\nu_j(x)|\le 1$. Bound $|\varphi|$ by its supremum and multiply by the surface area $\omega_{n-1}\varepsilon^{n-1}$ of the sphere to obtain the estimate. The exponent $n-1-\alpha$ is positive, so the bound tends to zero.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.2, Example 1.10, equation (1.11) and the ensuing inner boundary estimate, pp. 6–7](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=9).
