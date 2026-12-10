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

## Depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)
- [Unnormalized self-attention as a spherical Wasserstein-2 gradient flow](usa-wasserstein-gradient-flow.md)

## Proof depends on

- [Global well-posedness and spherical invariance of self-attention ODEs](spherical-self-attention-well-posedness.md)
- [Unnormalized self-attention as a spherical Wasserstein-2 gradient flow](usa-wasserstein-gradient-flow.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 3.2, Proposition 3.4, and Section 9 (Section 9.1 and Problem 5). <https://doi.org/10.1090/bull/1863>
- N. Karagodin, Y. Polyanskiy, and P. Rigollet, *Clustering in causal attention masking*, Advances in Neural Information Processing Systems 37 (NeurIPS 2024), Section 4 (Conjectures 1 and 2). <https://doi.org/10.52202/079017-3673>
