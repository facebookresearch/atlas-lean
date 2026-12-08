# Gaussian equivalence and large-step feature learning after one gradient step

For one first-layer gradient step ($n/d \to \psi_1$, $N/d \to \psi_2$), learning rates $\eta = \Theta(1)$ obey a Gaussian equivalence theorem while already reducing risk when $\mu_1 \mu_1^* \eta \ne 0$, whereas $\eta = \Theta(\sqrt{N})$ achieves $O(\tau^* + \sqrt{\tau^* d/n} + d/n)$, beating fixed kernels on $\operatorname{erf}$ and $\tanh$ teachers.

In the two-layer one-step gradient feature-learning model of Ba et al. on independent splits $(X, y)$ and $(\tilde{X}, \tilde{y})$ under Assumptions 1 and 2 with $n/d \to \psi_1$ and $N/d \to \psi_2$, let $R_0(\lambda)$ and $R_1(\lambda)$ denote the prediction risks of second-layer ridge regression before and after one first-layer gradient step:

1. **Gaussian equivalence and strict improvement at $\eta = \Theta(1)$ (Theorems 5 and 7).** Assume in addition that the activation $\sigma$ is odd. Then after any fixed $t \in \mathbb{N}$ gradient steps with $\eta = \Theta(1)$, the Gaussian equivalence theorem holds ($|R_{\mathrm{CK}}(\lambda) - R_{\mathrm{GE}}(\lambda)| = o_{d, \mathbb{P}}(1)$, Theorem 5). Moreover, after $t = 1$ step,

$$
R_0(\lambda) - R_1(\lambda) \xrightarrow{\mathbb{P}} \delta(\eta, \lambda, \psi_1, \psi_2) \ge 0,
$$

where $\delta(\eta, \lambda, \psi_1, \psi_2) > 0$ strictly whenever $\mu_1$, the teacher's first Hermite coefficient $\mu_1^*$, and $\eta$ are all nonzero (Theorem 7).
2. **Large-step feature learning at $\eta = \Theta(\sqrt{N})$ (Theorem 11 and Corollary 12).** Under the hypotheses of Lemma 10 (bounded activation $\sigma$ and teacher $f^*$ with approximation residual $\tau^*$ as defined in Lemma 10), there exist constants $C, \psi_1^* > 0$ such that for any $n/d > \psi_1^*$ and ridge penalty $n^{\varepsilon - 1} < N^{-1} \lambda < n^{-\varepsilon}$ (for small $\varepsilon > 0$), with probability $1$ as $n, d, N \to \infty$,

$$
R_1(\lambda) \le 10 \tau^* + C \left(\sqrt{\tau^* \frac{d}{n}} + \frac{d}{n}\right),
$$

which strictly outperforms the initial random-features kernel on nonlinear single-index teachers such as $\operatorname{erf}$ and $\tanh$ (Corollary 12).

## Depends on

- [Rank-one spike in the first-layer one-step gradient update](one-step-gradient-rank-one-spike.md)
- [Fixed-kernel lower bound for high-dimensional spherical targets](fixed-kernel-lower-bound-for-single-index-models.md)

## Proof depends on

- [Rank-one spike in the first-layer one-step gradient update](one-step-gradient-rank-one-spike.md)
- [Fixed-kernel lower bound for high-dimensional spherical targets](fixed-kernel-lower-bound-for-single-index-models.md)

## Expansion

A complete expansion develops Theorems 5, 7, 11 and Corollary 12 of Ba, Erdogdu, Suzuki, Wang, Wu, and Yang (2022):

1. **Conditional Gaussian equivalence for $\eta = \Theta(1)$ (Theorem 5).** Show that for fixed $t$ steps with $\eta = \Theta(1)$ and odd $\sigma$, the neurons of $W_t$ remain nearly orthogonal so the Gaussian equivalence property transfers from $W_0$ to $W_t$.
2. **Risk improvement under $\eta = \Theta(1)$ (Theorem 7).** Compute the asymptotic risk difference $\delta(\eta, \lambda, \psi_1, \psi_2)$ via Appendix C.3 Equation (C.28) and prove positivity whenever $\mu_1 \mu_1^* \eta \ne 0$.
3. **Nonlinear feature alignment at $\eta = \Theta(\sqrt{N})$ (Lemma 10, Theorem 11, and Corollary 12).** Exploit the rank-one spike $\eta \sqrt{N} A$ inside $\sigma(W_1^\top x)$ to construct a low-norm second-layer witness achieving risk $O(\tau^* + \sqrt{\tau^* d/n} + d/n)$ and verify strict separation over fixed kernels for $\operatorname{erf}$ / $\tanh$ teachers.

## Sources

- J. Ba, M. A. Erdogdu, T. Suzuki, Z. Wang, D. Wu, and G. Yang, *High-dimensional asymptotics of feature learning: how one gradient step improves the representation*, Advances in Neural Information Processing Systems 35 (NeurIPS 2022), 37932–37946, Theorem 5, Theorem 7, Lemma 10, Theorem 11, and Corollary 12. <https://doi.org/10.52202/068431-2749>
