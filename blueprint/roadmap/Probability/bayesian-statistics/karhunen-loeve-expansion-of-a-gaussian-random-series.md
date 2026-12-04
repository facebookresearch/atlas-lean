# Karhunen–Loève expansion of a Gaussian random series

Let $H$ be a separable real Hilbert space with orthonormal basis $(\varphi_j)_{j \ge 1}$, let $(\gamma_j)_{j \ge 1}$ be nonnegative real numbers with $\sum_j \gamma_j^2 < \infty$, and let $(\xi_j)_{j \ge 1}$ be independent standard normal random variables on a probability space $(\Omega, \mathcal{F}, \mathbb{P})$. Put

$$u_N = \sum_{j=1}^N \gamma_j\, \xi_j\, \varphi_j \qquad (N \ge 1).$$

**Theorem.**

1. $(u_N)$ is a Cauchy sequence in $L^2(\Omega; H)$, so it converges in $L^2(\Omega; H)$ to an $H$-valued random variable

    $$u = \sum_{j=1}^\infty \gamma_j\, \xi_j\, \varphi_j, \qquad \mathbb{E}\,\|u\|^2 = \sum_{j=1}^\infty \gamma_j^2.$$

2. $u$ is a centered Gaussian random variable in $H$: for every $\ell \in H$, $\langle \ell, u \rangle$ is a centered real Gaussian variable with variance $\sum_j \gamma_j^2 \langle \ell, \varphi_j \rangle^2$.
3. The covariance operator $C \ell = \mathbb{E}\bigl[\langle \ell, u \rangle\, u\bigr]$ of $u$ is $C = \sum_j \gamma_j^2\, \varphi_j \otimes \varphi_j$, that is $C\ell = \sum_j \gamma_j^2 \langle \ell, \varphi_j \rangle \varphi_j$. It is a positive self-adjoint trace-class operator with eigenpairs $C \varphi_k = \gamma_k^2 \varphi_k$ and trace $\sum_j \gamma_j^2$.

The series is the *Karhunen–Loève expansion* of the Gaussian measure $N(0, C)$, the law of $u$, and $(\varphi_j)$ is its *Karhunen–Loève basis*: $\gamma_j$ is the standard deviation in the direction $\varphi_j$. Applying Hairer's Proposition 4.17 to the tail covariance $C_N\ell = \sum_{j>N}\gamma_j^2\langle\ell,\varphi_j\rangle\varphi_j$ gives the truncation error $\mathbb{E}\|u-u_N\|^2 = \operatorname{tr} C_N = \sum_{j>N}\gamma_j^2$. Such series build and sample Gaussian priors on function spaces in [Bayesian inverse problems](bayesian-inverse-problems/README.md). Dashti and Stuart's Theorem 2.10 treats the more specific coefficients $\gamma_j \asymp j^{-s/d}$ in the Hilbert scale of a Laplacian-type eigenbasis, where faster decay gives samples in smoother Sobolev-type spaces.

**Proof reference.** This is the random-series construction in the proof of Hairer's Proposition 4.17, with $\lambda_j=\gamma_j^2$. Its Gaussianity and covariance are established there by reference to Exercise 4.7, and (4.7) gives the second moment.

## Depends on

- [Positive trace and trace class on a real Hilbert space](../../Analysis/operator-theory/spectral-theory/trace-class-and-positive-trace/positive-real-trace/positive-real-hilbert-trace.md), for the real positive covariance operator and its trace in item 3.

## Proof depends on

- [Trace of a positive diagonal real-Hilbert operator](../../Analysis/operator-theory/spectral-theory/trace-class-and-positive-trace/positive-real-trace/positive-diagonal-basis-trace.md), for the covariance and tail trace formulas in item 3.
- [Closure of Gaussian laws under $L^2$ limits](../distributions/continuous/closure-of-gaussian-laws-under-l-limits/of-tendsto-e-lp-norm.md), for the Gaussianity of $u$ (equivalently of every $\langle \ell, u \rangle$) as an $L^2$ limit of the Gaussian vectors $u_N$.

## Sources

- M. Hairer, *An Introduction to Stochastic PDEs*, lecture notes, arXiv:0907.4178v2 (3 July 2023), <https://arxiv.org/abs/0907.4178v2>: §4, Definition 4.4 (Gaussian measures), covariance (4.2), Corollary 4.14 with (4.6), and Proposition 4.17 with its proof. For a positive symmetric trace-class operator $K$ with $K e_j = \lambda_j e_j$, the proof constructs $\sum_j\sqrt{\lambda_j}\,\xi_j e_j$ in mean square with centered Gaussian law and covariance $K$; (4.7) gives its second moment $\operatorname{tr}K$. Here $\lambda_j=\gamma_j^2$; for the truncation error use $\lambda_j=0$ for $j\le N$ and $\lambda_j=\gamma_j^2$ otherwise.
- M. Dashti and A. M. Stuart, *The Bayesian approach to inverse problems*, lecture notes, arXiv:1302.6989v4 (2 July 2015), <https://arxiv.org/abs/1302.6989v4>: §2.4, Gaussian priors and the random series (2.8)–(2.9), Remarks 2.11 (Karhunen–Loève terminology and directional standard deviations), and Theorems 2.10 and 2.12 (sample smoothness under the power-law coefficient hypothesis).
