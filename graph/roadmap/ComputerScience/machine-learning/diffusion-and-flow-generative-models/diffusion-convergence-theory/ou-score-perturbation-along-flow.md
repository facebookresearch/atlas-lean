# Score increments along the Ornstein–Uhlenbeck probability flow

Let $d\ge 1$ be an integer, fix a horizon $U>0$, and let $q_u$ be the forward Ornstein–Uhlenbeck marginal at time $u\in[0,U]$ from a law $q_0$ on $\mathbb R^d$ with finite second moment. Use the normalization with drift $-x$ and diffusion coefficient $\sqrt{2}I_d$, where $I_d$ is the identity matrix. Write $q_u$ also for its density. Suppose that for every $u\in[0,U]$, this density is positive and differentiable and its score $\nabla\log q_u$ is globally $L$-Lipschitz in the Euclidean norm, for a common $L\ge 1$. Let $X_0\sim q_0$ and let $X_u$ solve $\dot X_u=-X_u-\nabla\log q_u(X_u)$ on $[0,U]$. For $0<s<t\le U$ and $h=t-s$, the squared score increment has the following bounds, with expectation over $X_0$ and Euclidean norm on the score vectors:

- For any fixed $a>0$, if $s\ge a/L$, then $\mathbb E\|\nabla\log q_t(X_t)-\nabla\log q_s(X_s)\|^2\le C_a L^3 d h^2$.
- For any fixed $b>0$, if $t/2\le s<t\le b/L$, then $\mathbb E\|\nabla\log q_t(X_t)-\nabla\log q_s(X_s)\|^2\le C_b L^2 d h^2/t$.

The positive constants $C_a$ and $C_b$ depend only on $a$ and $b$, respectively.

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)

## Proof depends on

- [Probability-flow ODE matches forward diffusion marginals](../flow-matching-and-probability-flow-ode/probability-flow-ode-marginal-equivalence.md)

## Sources

- S. Chen, S. Chewi, H. Lee, Y. Li, J. Lu, and A. Salim, The probability flow ODE is provably fast, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), §B, Corollary 1, p. 15. https://proceedings.neurips.cc/paper_files/paper/2023/file/d84a27ff694345aacc21c72097a69ea2-Paper-Conference.pdf
