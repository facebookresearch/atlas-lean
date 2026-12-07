# Value-matrix spectral regimes and non-collapsing attention dynamics

Replacing the identity value matrix $V = I_d$ by a general matrix $V \in \mathbb{R}^{d \times d}$ alters spherical self-attention qualitatively: positive-definite $V$ clusters onto eigenspaces, $V = -I_d$ disperses tokens repulsively, and skew-symmetric $V$ generates rotating consensus orbits off $\ker V$.

Let $d \ge 2$, $n \ge 2$, $\beta \ge 0$, and consider the continuous-time spherical self-attention ODE with $Q = K = I_d$ and a general value matrix $V \in \mathbb{R}^{d \times d}$:

$$
\dot{x}_i(t) = \mathbf{P}_{x_i(t)^\perp}\!\left(\sum_{j=1}^{n} A_{ij}(x(t))\, V x_j(t)\right), \qquad i \in \{1, \dots, n\}.
$$

As analyzed in Geshkovski, Letrouit, Polyanskiy, and Rigollet (2025, Section 7):

1. **Attractive / positive-definite regime.** When $V$ is symmetric positive definite (or has a unique simple real eigenvalue of maximal real part), tokens generically cluster onto the dominant eigenspace of $V$.
2. **Repulsive regime ($V = -I_d$).** Reversing the sign of the value matrix turns the unnormalized interaction flow into spherical Wasserstein-$2$ gradient descent of $\mathcal{E}_\beta$, driving tokens apart toward energy-minimizing dispersed spherical codes (the uniform measure on $\mathbb{S}^{d-1}$ in the mean-field limit).
3. **Skew-symmetric / orthogonal regime.** When $V^\top = -V$ is nonzero skew-symmetric, $\langle x, V x \rangle = 0$, so at any consensus configuration $x_1 = \cdots = x_n = x$ with $x \notin \ker V$, the velocity $\dot{x} = V x$ is nonzero and generates rigid rotational consensus trajectories $x(t) = e^{tV} x(0)$ rather than static point equilibria.

## Expansion

A complete expansion isolates the three spectral regimes into separate proved theorems:

1. **Repulsive $V = -I_d$ energy descent.** Prove that for USA with $V = -I_d$, $\frac{d}{dt} \mathcal{E}_\beta(\mu_t) = -\int \|\mathcal{X}_{\mathrm{USA}}[\mu_t]\|_2^2\,d\mu_t \le 0$, and characterize global minimizers (the uniform measure on $\mathbb{S}^{d-1}$ for positive-definite spherical kernels).
2. **Diagonalizable positive-spectrum clustering.** Prove convergence of tokens onto the top eigenspace of symmetric $V \succ 0$ when all tokens have positive projection onto that eigenspace.
3. **Skew-symmetric rotational invariant.** Show that for $V^\top = -V$, consensus solutions satisfy $\dot{x} = Vx$ with $x(t) = e^{tV} x(0)$ and analyze perturbations off the diagonal.

## Depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)
- [Unnormalized self-attention as a spherical Wasserstein-2 gradient flow](usa-wasserstein-gradient-flow.md)

## Proof depends on

- [Global well-posedness and spherical invariance of self-attention ODEs](spherical-self-attention-well-posedness.md)
- [Unnormalized self-attention as a spherical Wasserstein-2 gradient flow](usa-wasserstein-gradient-flow.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 7.1–7.2 (effect of value matrices). <https://doi.org/10.1090/bull/1863>
