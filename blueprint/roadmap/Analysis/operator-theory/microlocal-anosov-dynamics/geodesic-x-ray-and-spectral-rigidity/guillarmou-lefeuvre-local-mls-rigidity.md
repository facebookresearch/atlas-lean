# Guillarmou–Lefeuvre local marked-length-spectrum rigidity for Anosov manifolds

On any closed Riemannian manifold $(M, g_0)$ ($n \ge 2$) with Anosov geodesic flow and $s$-injective $I_2^{g_0}$ (in particular when $K_{g_0} \le 0$), every smooth metric $g$ sufficiently $C^N$-close to $g_0$ with $\mathcal{L}_g = \mathcal{L}_{g_0}$ is isometric to $g_0$ by a diffeomorphism isotopic to the identity.

Let $(M, g_0)$ be a closed connected smooth Riemannian manifold of dimension $n \ge 2$ whose geodesic flow is Anosov, and assume that the closed-geodesic X-ray transform $I_2^{g_0}$ on symmetric $2$-tensors is $s$-injective (which holds in particular whenever $K_{g_0} \le 0$, or whenever $n = 2$).

**Theorem (Guillarmou–Lefeuvre).** There exist a sufficiently large integer $N = N(n)$ and a constant $\varepsilon > 0$ depending on $(M, g_0)$ such that if $g$ is any smooth Riemannian metric on $M$ satisfying

$$
\|g - g_0\|_{C^N(M)} < \varepsilon \qquad \text{and} \qquad \mathcal{L}_g(c) = \mathcal{L}_{g_0}(c) \quad \text{for all } c \in \mathcal{C},
$$

then there exists a smooth diffeomorphism $\psi : M \to M$ isotopic to the identity such that $\psi^* g = g_0$.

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

- C. Guillarmou and T. Lefeuvre, *The marked length spectrum of Anosov manifolds*, Ann. of Math. (2) 190 (2019), no. 1, 321–344, Theorems 1 and 2, [DOI: 10.4007/annals.2019.190.1.6](https://doi.org/10.4007/annals.2019.190.1.6).
- C. Guillarmou, G. Knieper, and T. Lefeuvre, *Geodesic stretch, pressure metric and marked length spectrum rigidity*, Ergodic Theory Dynam. Systems 42 (2022), no. 3, 974–1022, [DOI: 10.1017/etds.2021.75](https://doi.org/10.1017/etds.2021.75).
