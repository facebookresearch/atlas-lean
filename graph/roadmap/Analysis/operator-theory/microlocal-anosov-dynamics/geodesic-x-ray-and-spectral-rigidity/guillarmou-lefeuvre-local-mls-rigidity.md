# Guillarmou–Lefeuvre local marked-length-spectrum rigidity for Anosov manifolds

If $(M, g_0)$ is a closed surface with Anosov geodesic flow, or a closed manifold of dimension $n \ge 3$ with Anosov geodesic flow and nonpositive sectional curvature, then every smooth metric $g$ sufficiently $C^N$-close to $g_0$ with the same marked length spectrum is isometric to $g_0$: $\psi^* g = g_0$ for some diffeomorphism $\psi$.

Let $(M, g_0)$ be either a closed smooth Riemannian surface with Anosov geodesic flow, or a closed smooth Riemannian manifold of dimension $n \ge 3$ with Anosov geodesic flow and nonpositive sectional curvature.

**Theorem (Guillarmou–Lefeuvre).** Let $N > 3n/2 + 8$. There exists $\varepsilon > 0$ such that if $g$ is any smooth Riemannian metric on $M$ satisfying

$$
\|g - g_0\|_{C^N(M)} < \varepsilon \qquad \text{and} \qquad \mathcal{L}_g(c) = \mathcal{L}_{g_0}(c) \quad \text{for all } c \in \mathcal{C},
$$

then there exists a diffeomorphism $\psi : M \to M$ such that $\psi^* g = g_0$.

## Expansion

A complete expansion of the Guillarmou–Lefeuvre (2019) proof should break down into:

- **Ebin's slice theorem (solenoidal gauge):** show that for $g$ sufficiently $C^N$-close to $g_0$, there is a diffeomorphism $\psi$ near $\mathrm{id}_M$ such that $h := \psi^* g - g_0$ is divergence-free with respect to $g_0$ ($\delta_{g_0} h = 0$) and small in $C^{N - 1}$.
- **Structural stability conjugacy and nonlinear remainder (Guillarmou–Lefeuvre 2019, §§3–4):** construct the Anosov structural-stability orbit conjugacy $\Phi_g : S_{g_0} M \to S_g M$ with controlled Hölder regularity in $g$, expand the closed-orbit length identity $\mathcal{L}_g = \mathcal{L}_{g_0}$ into $\pi_2^* h = X_{g_0} u + Q(h)$ with a quadratic Hölder/Sobolev remainder $Q(h)$, and control the constant mode $\langle \pi_2^* h, 1 \rangle_{L^2(S_{g_0} M)}$ (whose vanishing at first order follows from $\mathcal{L}_g = \mathcal{L}_{g_0}$ and the volume/Liouville relation).
- **Bootstrap via Guillarmou's elliptic X-ray normal operator:** apply $\Pi_2^{g_0}$ to $\pi_2^* h - X_{g_0} u = Q(h)$ (using $\Pi_2^{g_0}(X_{g_0} u) = 0$) and combine the stability bound for $\Pi_2^{g_0}$ on solenoidal mean-zero $2$-tensors with the quadratic bound on $Q(h)$ and the constant-mode estimate to force $h = 0$ for $\varepsilon$ sufficiently small.

## Depends on

- [Marked length spectrum and the Burns–Katok rigidity conjecture](marked-length-spectrum-and-burns-katok-conjecture.md)
- [First variation of the marked length spectrum](first-variation-of-marked-length-spectrum.md)
- [Guillarmou's microlocal X-ray normal operator on Anosov manifolds](guillarmou-x-ray-normal-operator-on-anosov-manifolds.md)
- [Solenoidal injectivity on closed manifolds of nonpositive curvature](s-injectivity-nonpositive-curvature-closed-manifolds.md)

## Proof depends on

- [First variation of the marked length spectrum](first-variation-of-marked-length-spectrum.md)
- [Guillarmou's microlocal X-ray normal operator on Anosov manifolds](guillarmou-x-ray-normal-operator-on-anosov-manifolds.md)
- [Solenoidal injectivity on closed manifolds of nonpositive curvature](s-injectivity-nonpositive-curvature-closed-manifolds.md)
- [Solenoidal injectivity of all orders on Anosov surfaces](s-injectivity-anosov-surfaces-all-orders.md)

## Sources

- C. Guillarmou and T. Lefeuvre, *The marked length spectrum of Anosov manifolds*, Ann. of Math. (2) 190 (2019), no. 1, 321–344, Theorem 1 and Corollary 1.1, [DOI: 10.4007/annals.2019.190.1.6](https://doi.org/10.4007/annals.2019.190.1.6).
- C. Guillarmou, G. Knieper, and T. Lefeuvre, *Geodesic stretch, pressure metric and marked length spectrum rigidity*, Ergodic Theory Dynam. Systems 42 (2022), no. 3, 974–1022, [DOI: 10.1017/etds.2021.75](https://doi.org/10.1017/etds.2021.75).
