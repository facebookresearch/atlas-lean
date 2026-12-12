# Termination and coverage of the elliptical planner

Let $\tilde M = (\phi_{0:H-1}, \mu_{0:H-1})$ be an $H$-step model of a [low-rank MDP](low-rank-mdp.md) with embedding dimension $d$, so in particular $\lVert \phi_h(x,a) \rVert_2 \le 1$ for all $h, x, a$, and let $\beta > 0$. Run the [elliptical planner](elliptical-planner.md) on $\tilde M$ with $\tilde h = H - 1$ and threshold $\beta$, and let $T$ be the number of iterations in which it does not halt. Then

$$
T \le \frac{4d \log(1 + 4/\beta)}{\beta},
$$

so the planner halts after at most $T + 1$ iterations. If $T \ge 1$, its output $\rho$ satisfies, for every policy $\pi$,

$$
\mathbb{E}\Big[\phi_{H-1}(x_{H-1}, a_{H-1})^{\mathsf T} \big(\Sigma_\rho + I/T\big)^{-1} \phi_{H-1}(x_{H-1}, a_{H-1}) \,\Big|\, \tilde M, \pi\Big] \le T\beta, \qquad \Sigma_\rho = \frac1T \sum_{t=1}^{T} \Sigma_{\pi_t}.
$$

If $T = 0$, the planner halts at once, and its halting condition says that $\mathbb{E}[\lVert \phi_{H-1}(x_{H-1}, a_{H-1}) \rVert_2^2 \mid \tilde M, \pi] \le \beta$ for every policy $\pi$.

## Depends on

- [Elliptical planner](elliptical-planner.md)
- [Low-rank MDP](low-rank-mdp.md)

## Proof depends on

- [Elliptical potential bound for positive semidefinite increments](elliptical-potential-for-psd-matrices.md)

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020). Numbers from the authors' version arXiv:2006.10814v2: Appendix C.3, Lemma 17 and its proof, which applies Lemma 26 and Corollary 27 with $\lambda = 1$. <https://arxiv.org/abs/2006.10814v2>
