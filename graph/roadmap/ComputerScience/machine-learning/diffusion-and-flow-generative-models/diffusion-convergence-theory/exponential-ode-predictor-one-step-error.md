# One-step Wasserstein error of the exponential ODE predictor

Let $d\ge 1$ be an integer, let $T>0$, and let $q_u^{\mathrm{fwd}}$ denote the forward Ornstein–Uhlenbeck marginals from a law on $\mathbb R^d$ with finite second moment, using drift $-x$ and diffusion coefficient $\sqrt{2}I_d$, where $I_d$ is the identity matrix. Set $q_t=q_{T-t}^{\mathrm{fwd}}$ for $0\le t\le T$ and suppose each $q_t$ has a positive differentiable density whose score $\nabla\log q_t$ is globally $L$-Lipschitz in the Euclidean norm for a common $L\ge 1$. Take $0\le t_0<T$, let $X\sim q_{t_0}$, and let $s:\mathbb R^d\to\mathbb R^d$ be a measurable score estimate with $\mathbb E\|s(X)-\nabla\log q_{t_0}(X)\|^2\le\varepsilon_{\mathrm{sc}}^2$, where $\varepsilon_{\mathrm{sc}}\ge 0$. For $h>0$, let $\mu$ be the law at $t_0+h$ of the solution to $\dot x_t=x_t+\nabla\log q_t(x_t)$ started at $x_{t_0}=X$. Let $\widehat\mu$ be the law of $e^hX+(e^h-1)s(X)$. There are universal constants $c,C>0$ such that, if $h\le c/L$ and $h\le (T-t_0)/2$, then

$$
W_2(\mu,\widehat\mu)\le C\left(L\sqrt d\,h^2\max\{\sqrt L,(T-t_0)^{-1/2}\}+h\varepsilon_{\mathrm{sc}}\right).
$$

Here $W_2$ is the infimum of the root mean square Euclidean distance over couplings of the two laws.

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)

## Proof depends on

- [Score increments along the Ornstein–Uhlenbeck probability flow](ou-score-perturbation-along-flow.md)
- [Probability-flow ODE matches forward diffusion marginals](../flow-matching-and-probability-flow-ode/probability-flow-ode-marginal-equivalence.md)

## Sources

- S. Chen, S. Chewi, H. Lee, Y. Li, J. Lu, and A. Salim, The probability flow ODE is provably fast, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), §C, Lemma 4, p. 16; predictor update in §2.2, equation (5), p. 4. https://proceedings.neurips.cc/paper_files/paper/2023/file/d84a27ff694345aacc21c72097a69ea2-Paper-Conference.pdf
