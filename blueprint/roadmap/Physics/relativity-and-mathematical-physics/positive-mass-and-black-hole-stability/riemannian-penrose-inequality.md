# Riemannian Penrose inequality

For an asymptotically flat $3$-manifold with $R(g) \ge 0$ and outermost minimal boundary $\Sigma$ of area $A$, the ADM mass satisfies $m_{\mathrm{ADM}}(g) \ge \sqrt{A/(16\pi)}$, with equality uniquely for exterior spatial Schwarzschild.

Let $(M, g)$ be a complete smooth asymptotically flat Riemannian $3$-manifold with nonnegative scalar curvature $R(g) \ge 0$ and compact nonempty boundary $\partial M = \Sigma$. Assume $\Sigma$ is an **outermost minimal surface** in $(M, g)$, meaning $\Sigma$ has vanishing mean curvature ($H_\Sigma = 0$) and $(M, g)$ contains no other compact minimal surface enclosing any component of $\Sigma$. Let $A = \operatorname{Area}_g(\Sigma)$ be the total area of $\Sigma$.

**Theorem (Riemannian Penrose inequality: Huisken–Ilmanen 2001; Bray 2001).**

1. **Connected-horizon bound (Huisken–Ilmanen 2001):** If $\Sigma_0$ is any single connected component of the outermost minimal boundary $\Sigma$ with area $A_0 = \operatorname{Area}_g(\Sigma_0)$, then

$$
m_{\mathrm{ADM}}(g) \ge \sqrt{\frac{A_0}{16\pi}}.
$$

2. **Full multi-component bound (Bray 2001):** Without assuming $\Sigma$ is connected, the total area $A = \operatorname{Area}_g(\Sigma)$ satisfies

$$
m_{\mathrm{ADM}}(g) \ge \sqrt{\frac{A}{16\pi}}.
$$

3. **Rigidity:** Equality $m_{\mathrm{ADM}}(g) = \sqrt{A/(16\pi)}$ holds if and only if $(M, g)$ is globally isometric to the exterior spatial Schwarzschild manifold on $\mathbb{R}^3 \setminus B_{m/2}(0)$ with metric $(1 + \frac{m}{2r})^4 \delta$ of mass $m = m_{\mathrm{ADM}}(g) > 0$.

Huisken and Ilmanen proved (1) using weak (level-set) inverse mean curvature flow and monotonicity of the Hawking mass; Bray proved (2) using a conformal flow of metrics coupled to the Riemannian positive mass theorem.

## Depends on

- [Riemannian positive mass theorem (Schoen–Yau)](riemannian-positive-mass-theorem.md)
- [Schwarzschild metric](../../physical-cosmology/black-holes/schwarzschild-metric.md)

## Proof depends on

- [Riemannian positive mass theorem (Schoen–Yau)](riemannian-positive-mass-theorem.md)
- [Schwarzschild equality examples at every positive mass](../../../Geometry/riemannian-geometry/hyperboloidal-end-replacement/schwarzschild-equality-examples.md)

## Sources

- G. Huisken and T. Ilmanen, "The inverse mean curvature flow and the Riemannian Penrose inequality", *Journal of Differential Geometry* 59 (2001), 353–437. https://doi.org/10.4310/jdg/1090349447, Main Theorem (weak inverse mean curvature flow proof for connected horizons).
- H. L. Bray, "Proof of the Riemannian Penrose inequality using the positive mass theorem", *Journal of Differential Geometry* 59 (2001), 177–267. https://doi.org/10.4310/jdg/1090349428, Theorem 1 (conformal flow proof of the full multi-component Riemannian Penrose inequality).
- D. A. Lee, *Geometric Relativity*, Graduate Studies in Mathematics 201, AMS, 2019. https://doi.org/10.1090/gsm/201, Chapter 4, §§4.2–4.3, Theorems 4.2 and 4.19 (both proofs of the Riemannian Penrose inequality).
