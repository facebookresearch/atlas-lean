# Alessandrini–Vessella conditional Lipschitz stability for piecewise-constant conductivities

When conductivities lie in a finite-dimensional piecewise-constant class over a known $N$-region partition of $\Omega \subset \mathbb{R}^d$ ($d \ge 3$), the inverse conductivity map $\Lambda_\gamma \mapsto \gamma$ satisfies a conditional Lipschitz stability estimate, in contrast to logarithmic stability on Sobolev balls.

**Theorem (Alessandrini–Vessella, 2005).** Let $d \ge 3$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with Lipschitz boundary, and let $\mathcal{A}(\lambda, \{D_j\}_{j=1}^N)$ be a [piecewise-constant admissible conductivity class](piecewise-constant-conductivity-class.md) satisfying the interface-chain $C^{1,\alpha}$ regularity conditions of that definition. Then there exists a constant $C > 0$, depending only on $d, \Omega, \lambda, N$, and the geometric regularity parameters $(r_0, L, \alpha)$ of $\{D_j\}_{j=1}^N$, such that for every pair $\gamma^{(1)}, \gamma^{(2)} \in \mathcal{A}(\lambda, \{D_j\}_{j=1}^N)$,

$$
\|\gamma^{(1)} - \gamma^{(2)}\|_{L^\infty(\Omega)} \le C\, \|\Lambda_{\gamma^{(1)}} - \Lambda_{\gamma^{(2)}}\|_{H^{1/2}(\partial\Omega) \to H^{-1/2}(\partial\Omega)}.
$$

As shown by Rondi (2006), the stability constant $C$ necessarily grows at least exponentially with the number of subdomains $N$ in general (for instance on concentric shells in the unit ball), reconciling conditional Lipschitz stability at fixed $N$ with Mandache's exponential instability as $N \to \infty$.

## Expansion

Decompose the proof into four stages: (1) construction and asymptotic estimates of singular Green solutions $G_{\gamma}(\cdot, y)$ with poles approaching boundary and interior interface points; (2) quantitative unique continuation (three-spheres inequalities) for solutions of $\nabla \cdot (\gamma \nabla u) = 0$ across $C^{1,\alpha}$ conductivity interfaces; (3) inductive layer-stripping via Alessandrini's identity proving a local quantitative lower bound on $\|\Lambda_{\gamma^{(1)}} - \Lambda_{\gamma^{(2)}}\|$ in terms of $|\gamma^{(1)}_j - \gamma^{(2)}_j|$ layer by layer from $\partial\Omega$ inward; and (4) finite-dimensional compactness and norm equivalence on $[\lambda^{-1}, \lambda]^N$ upgrading the local bound to global Lipschitz stability.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Finite-dimensional piecewise-constant conductivity class](piecewise-constant-conductivity-class.md)

## Proof depends on

- [Alessandrini's identity for conductivity Dirichlet-to-Neumann maps](alessandrini-identity.md)
- [Finite-dimensional piecewise-constant conductivity class](piecewise-constant-conductivity-class.md)
- [Symmetry, positivity, and monotonicity of the Dirichlet-to-Neumann map](dtn-map-symmetry-and-monotonicity.md)

## Sources

- G. Alessandrini and S. Vessella, [*Lipschitz stability for the inverse conductivity problem*](https://doi.org/10.1016/j.aam.2004.12.002), Adv. in Appl. Math. 35(2) (2005), 207–241: Section 2 (main Lipschitz stability theorem).
- L. Rondi, [*A remark on a paper by Alessandrini and Vessella*](https://doi.org/10.1016/j.aam.2004.12.003), Adv. in Appl. Math. 36(1) (2006), 67–69 (exponential growth of the Lipschitz constant in $N$).
