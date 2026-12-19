# Value-matrix spectral regimes of attention dynamics

For a general value matrix $V \in \mathbb{R}^{d \times d}$ in place of $V = I_d$, the case $V = -I_d$ makes the interaction energy $\mathcal{E}_\beta$ decrease along trajectories, with the uniform measure as its unique global minimiser, while clustering and limit shapes for general $(Q, K, V)$ remain open problems.

Let $d \ge 2$, $n \ge 2$, $\beta > 0$, and consider the continuous-time spherical self-attention ODE with query, key, and value matrices $Q, K, V \in \mathbb{R}^{d \times d}$:

$$
\dot{x}_i(t) = \mathbf{P}_{x_i(t)^\perp}\!\left(\sum_{j=1}^{n} A_{ij}(x(t))\, V x_j(t)\right), \qquad i \in \{1, \dots, n\}.
$$

1. **Open problem for general $(Q, K, V)$ (Section 9, Problem 5, and causal Conjectures 1–2).** Geshkovski, Letrouit, Polyanskiy, and Rigollet (2025, Section 9, Problem 5) pose the open question: "Is it possible to extend the clustering results of Table 1 to other cases of $(Q, K, V)$? What are the resulting limit shapes?" In the causal-attention setting, Karagodin, Polyanskiy, and Rigollet (NeurIPS 2024, Section 4) state two conjectures for the causal dynamics with arbitrary $Q, K$. Conjecture 1: if $V$ is diagonalizable with $d$ different positive real eigenvalues and $\xi$ is a unit vector with $V\xi = \lambda_{\max}\xi$, then for almost every initialization every token converges to $\xi$ or $-\xi$. Conjecture 2: if the largest eigenvalue $\lambda_{\max} > 0$ of $V$ is real with eigenspace $L$ of dimension at least $2$, and every $z \in L^\perp$ has $Vz \in L^\perp$ and $\langle Vz, z \rangle < \lambda_{\max}\|z\|^2$, then for almost every initialization every token converges to $\xi$, the normalized $L$-component of $x_1(0)$.

2. **Repulsive regime ($V = -I_d$).** For $V = -I_d$ the interaction energy $\mathcal{E}_\beta$ decreases along trajectories (Section 3.2), and its unique global minimiser over $\mathcal{P}(\mathbb{S}^{d-1})$ is the uniform measure (Proposition 3.4); a complete characterization of long-time particle dynamics in the repulsive case remains open (Section 9.1).

## Expansion

A complete expansion isolates the proved repulsive energy structure and open spectral conjectures into focused leaves:

1. **Repulsive $V = -I_d$ energy descent and uniform minimiser (Section 3.2, Proposition 3.4).** Formalize monotonicity of $\mathcal{E}_\beta$ under $V = -I_d$ and uniqueness of the uniform measure as the global minimiser on $\mathcal{P}(\mathbb{S}^{d-1})$.
2. **Causal value-matrix conjectures (Karagodin, Polyanskiy, and Rigollet, Section 4, Conjectures 1–2).** Record the precise eigenspace-concentration conjectures for general $Q, K$ and positive-spectrum $V$.

- Prove that if $t \mapsto \mu_t$ solves the [self-attention continuity equation](self-attention-continuity-equation.md) with $Q = K = I_d$ and $V = -I_d$, that is, with the vector field $-\mathcal{X}_{\mathrm{SA}}[\mu_t]$ in place of $\mathcal{X}_{\mathrm{SA}}[\mu_t]$, then the [interaction energy](spherical-attention-interaction-energy.md) satisfies $\frac{d}{dt}\mathcal{E}_\beta(\mu_t) = -\int_{\mathbb{S}^{d-1}} \|\mathcal{X}_{\mathrm{SA}}[\mu_t](x)\|_2^2\, Z_\beta[\mu_t](x)\, d\mu_t(x)$ (not covered in Geshkovski, Letrouit, Polyanskiy and Rigollet, 2025, arXiv:2312.10794v5, §3.2, (3.6), p. 11).
- Prove that for $d \ge 3$ and $\lambda = \frac{d-2}{2}$, the Gegenbauer polynomials $C_k^\lambda$, normalized by $(1 - 2tr + r^2)^{-\lambda} = \sum_{k \ge 0} C_k^\lambda(t)\, r^k$, satisfy $\int_{-1}^{1} t^\ell\, C_k^\lambda(t)\, (1 - t^2)^{\lambda - \frac12}\, dt > 0$ for all integers $\ell \ge k \ge 0$ with $\ell - k$ even, and $\int_{-1}^{1} t^\ell\, C_k^\lambda(t)\, (1 - t^2)^{\lambda - \frac12}\, dt = 0$ for all other integers $k, \ell \ge 0$ (stated without proof in Geshkovski, Letrouit, Polyanskiy and Rigollet, 2025, arXiv:2312.10794v5, proof of Proposition 3.4, p. 12).
- Prove that for $d \ge 3$, $\lambda = \frac{d-2}{2}$ and $\beta > 0$, every integer $k \ge 1$ satisfies $\int_{-1}^{1} e^{\beta t}\, C_k^\lambda(t)\, (1 - t^2)^{\lambda - \frac12}\, dt > 0$ (Geshkovski, Letrouit, Polyanskiy and Rigollet, 2025, arXiv:2312.10794v5, proof of Proposition 3.4, p. 12).
- Prove that for $\lambda > 0$ every integer $k \ge 0$ satisfies $C_k^\lambda(1) > 0$ (used without proof in Geshkovski, Letrouit, Polyanskiy and Rigollet, 2025, arXiv:2312.10794v5, proof of Proposition 3.4, p. 12, citing F. Dai and Y. Xu, *Approximation theory and harmonic analysis on spheres and balls*, 2013, Section 1.2).
- Prove that for $d \ge 3$, $\lambda = \frac{d-2}{2}$ and $\beta > 0$, the uniform [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) $\sigma_d$ on $\mathbb{S}^{d-1}$ is the unique minimizer of $\mathcal{E}_\beta$ over $\mathcal{P}(\mathbb{S}^{d-1})$ if and only if every integer $k \ge 1$ satisfies $\int_{-1}^{1} e^{\beta t}\, C_k^\lambda(t)\, (1 - t^2)^{\lambda - \frac12}\, dt > 0$ (used without proof in Geshkovski, Letrouit, Polyanskiy and Rigollet, 2025, arXiv:2312.10794v5, proof of Proposition 3.4, p. 12, citing D. Bilyk and F. Dai, *Geodesic distance Riesz energy on the sphere*, 2019, Proposition 2.2).
- Prove that for $\beta > 0$ every integer $k \ge 1$ satisfies $\int_0^{2\pi} e^{\beta\cos\theta}\cos(k\theta)\, d\theta > 0$ (not covered in Geshkovski, Letrouit, Polyanskiy and Rigollet, 2025, arXiv:2312.10794v5, proof of Proposition 3.4, p. 12).
- Prove that for $d = 2$ and $\beta > 0$, the uniform [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) $\sigma_2$ on $\mathbb{S}^1$ is the unique minimizer of $\mathcal{E}_\beta$ over $\mathcal{P}(\mathbb{S}^1)$ if and only if every integer $k \ge 1$ satisfies $\int_0^{2\pi} e^{\beta\cos\theta}\cos(k\theta)\, d\theta > 0$ (not covered in Geshkovski, Letrouit, Polyanskiy and Rigollet, 2025, arXiv:2312.10794v5, proof of Proposition 3.4, p. 12).

## Depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)
- [Unnormalized self-attention as a spherical Wasserstein-2 gradient flow](usa-wasserstein-gradient-flow.md)

## Proof depends on

- [Global well-posedness and spherical invariance of self-attention ODEs](spherical-self-attention-well-posedness.md)
- [Unnormalized self-attention as a spherical Wasserstein-2 gradient flow](usa-wasserstein-gradient-flow.md)
- [Mean-field continuity equation for self-attention](self-attention-continuity-equation.md)
- [Spherical self-attention interaction energy](spherical-attention-interaction-energy.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 3.2, Proposition 3.4, and Section 9 (Section 9.1 and Problem 5). <https://doi.org/10.1090/bull/1863>
- N. Karagodin, Y. Polyanskiy, and P. Rigollet, *Clustering in causal attention masking*, Advances in Neural Information Processing Systems 37 (NeurIPS 2024), Section 4 (Conjectures 1 and 2). <https://doi.org/10.52202/079017-3673>
- arXiv:2312.10794v5 (2025), read (SHA-256 22312109a3b8f70fa18aade191973de6073836a73d982feb1bf8bf415dd6f0c9); published as Bull. Amer. Math. Soc. 62 (2025), 427–479.
