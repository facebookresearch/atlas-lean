# Self-normalized bound for vector-valued martingales

For conditionally $R$-sub-Gaussian noise $\eta_t$ and predictable vectors $X_t$, the squared norm of the noise sum $S_t = \sum_{s \le t} \eta_s X_s$ in the inverse regularized [Gram matrix](../../multi-armed-bandits/linear-bandits/elliptical-gram.md) is at most $2R^2 \log(\det(\bar V_t)^{1/2} \det(V)^{-1/2} / \delta)$ for all $t$ at once, with probability at least $1-\delta$.

**Statement.** Let $(\Omega, \mathbb{P})$ be a probability space, $(\mathcal{F}_t)_{t \ge 0}$ a [filtration](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) indexed by $\mathbb{N}$, and $R \ge 0$. Let $(\eta_t)_{t \ge 1}$ be real-valued with $\eta_t$ $\mathcal{F}_t$-measurable and conditionally $R$-sub-Gaussian: for every $t \ge 1$ and $\lambda \in \mathbb{R}$, $e^{\lambda \eta_t}$ is integrable and, almost surely, its [conditional expectation](../../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md) satisfies

$$
\mathbb{E}\big[e^{\lambda \eta_t} \mid \mathcal{F}_{t-1}\big] \le \exp\Big(\frac{\lambda^2 R^2}{2}\Big).
$$

Let $d \ge 0$, let $(X_t)_{t \ge 1}$ be $\mathbb{R}^d$-valued with $X_t$ $\mathcal{F}_{t-1}$-measurable (no integrability of $X_t$ is assumed), and let $V$ be a $d \times d$ positive definite matrix. For $t \ge 0$ put

$$
\bar V_t = V + \sum_{s=1}^{t} X_s X_s^{\mathsf T}, \qquad S_t = \sum_{s=1}^{t} \eta_s X_s .
$$

Then for every $\delta > 0$, the set of outcomes at which, for every $t \ge 0$,

$$
\lVert S_t \rVert^2_{\bar V_t^{-1}} \le 2R^2 \log\Big( \frac{\det(\bar V_t)^{1/2} \det(V)^{-1/2}}{\delta} \Big),
$$

where $\lVert u \rVert_A^2 = u^{\mathsf T} A u$ and $\log$ is the real logarithm, has probability at least $1 - \delta$.

## Sources

- Y. Abbasi-Yadkori, D. Pál and Cs. Szepesvári, "Improved Algorithms for Linear Stochastic Bandits", Advances in Neural Information Processing Systems 24 (NIPS 2011), Section 3, Theorem 1 (p. 4; self-normalized bound for vector-valued martingales) and Theorem 2 (confidence ellipsoid). The source states the noise condition through the conditional expectation alone; the integrability of $e^{\lambda \eta_t}$ is an added hypothesis here. <https://proceedings.neurips.cc/paper_files/paper/2011/file/e1d5be1c7f2f456670de3d53c7b54f4a-Paper.pdf>
- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, "Provably Efficient Reinforcement Learning with Linear Function Approximation", Conference on Learning Theory (COLT 2020), PMLR 125. Numbers from arXiv:1907.05388v2: Theorem D.3 restates the bound with $\Lambda_0$ in place of $V$. <https://arxiv.org/abs/1907.05388v2>
