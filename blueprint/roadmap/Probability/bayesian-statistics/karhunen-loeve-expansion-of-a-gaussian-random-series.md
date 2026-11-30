# Karhunen–Loève expansion of a Gaussian random series

Let $H$ be a separable real Hilbert space with orthonormal basis $(\varphi_j)_{j \ge 1}$, let $(\gamma_j)_{j \ge 1}$ be real numbers with $\sum_j \gamma_j^2 < \infty$, and let $(\xi_j)_{j \ge 1}$ be independent standard normal random variables on a probability space $(\Omega, \mathcal{F}, \mathbb{P})$. Put

$$u_N = \sum_{j=1}^N \gamma_j\, \xi_j\, \varphi_j \qquad (N \ge 1).$$

**Theorem.** (Derived: the computation of the source's Theorem 2.10 with $t = 0$, which needs only $\sum_j \gamma_j^2 < \infty$; the source states that theorem for $\gamma_j \asymp j^{-s/d}$ and the scale $H^t$.)

1. $(u_N)$ is a Cauchy sequence in $L^2(\Omega; H)$, so it converges in $L^2(\Omega; H)$ to an $H$-valued random variable

    $$u = \sum_{j=1}^\infty \gamma_j\, \xi_j\, \varphi_j, \qquad \mathbb{E}\,\|u\|^2 = \sum_{j=1}^\infty \gamma_j^2.$$

2. $u$ is a centered Gaussian random variable in $H$: for every $\ell \in H$, $\langle \ell, u \rangle$ is a centered real Gaussian variable with variance $\sum_j \gamma_j^2 \langle \ell, \varphi_j \rangle^2$.
3. The covariance operator $C \ell = \mathbb{E}\bigl[\langle \ell, u \rangle\, u\bigr]$ of $u$ is $C = \sum_j \gamma_j^2\, \varphi_j \otimes \varphi_j$, that is $C\ell = \sum_j \gamma_j^2 \langle \ell, \varphi_j \rangle \varphi_j$. It is a positive self-adjoint trace-class operator with eigenpairs $C \varphi_k = \gamma_k^2 \varphi_k$ and trace $\sum_j \gamma_j^2$.

The series is the *Karhunen–Loève expansion* of the Gaussian measure $N(0, C)$, the law of $u$, and $(\varphi_j)$ is its *Karhunen–Loève basis*: $|\gamma_j|$ is the standard deviation of the measure in the direction $\varphi_j$. Truncating at $N$ terms leaves mean square error $\mathbb{E}\|u - u_N\|^2 = \sum_{j > N} \gamma_j^2$. Such series are the standard way to build and sample Gaussian priors on function spaces in [Bayesian inverse problems](bayesian-inverse-problems/README.md), and they are the priors for which [function-space MCMC](function-space-mcmc/README.md) is designed; when $(\varphi_j)$ are the eigenfunctions of a Laplacian-type operator, faster decay of $\gamma_j$ gives samples in smoother Sobolev-type spaces (the source's Theorem 2.10, in the Hilbert scale of that basis).

**Proof.** For $N > M$, orthonormality and independence give $\mathbb{E}\|u_N - u_M\|^2 = \sum_{j=M+1}^N \gamma_j^2\, \mathbb{E}\,\xi_j^2 = \sum_{j=M+1}^N \gamma_j^2 \to 0$, so $(u_N)$ is Cauchy in $L^2(\Omega; H)$, which is complete (a Bochner $L^2$ space of a Hilbert space), and the same computation gives $\mathbb{E}\|u\|^2$. Each $\langle \ell, u_N \rangle = \sum_{j \le N} \gamma_j \langle \ell, \varphi_j \rangle \xi_j$ is centered Gaussian, and these converge in $L^2(\mathbb{P})$ to $\langle \ell, u \rangle$, which is therefore centered Gaussian with the limiting variance. Finally $\mathbb{E}[\langle \ell, u \rangle \langle u, \ell' \rangle] = \sum_{j,k} \gamma_j \gamma_k \langle \ell, \varphi_j \rangle \langle \varphi_k, \ell' \rangle \mathbb{E}[\xi_j \xi_k] = \sum_j \gamma_j^2 \langle \ell, \varphi_j \rangle \langle \varphi_j, \ell' \rangle$, which identifies $C$.

## Depends on

Its statement uses only the notions recalled above.

## Proof depends on

- [Closure of Gaussian laws under $L^2$ limits](../distributions/continuous/closure-of-gaussian-laws-under-l-limits/of-tendsto-e-lp-norm.md), for the Gaussianity of $u$ (equivalently of every $\langle \ell, u \rangle$) as an $L^2$ limit of the Gaussian vectors $u_N$.

## Sources

- M. Dashti and A. M. Stuart, *The Bayesian approach to inverse problems*, lecture notes, arXiv:1302.6989v4 (2 July 2015), <https://arxiv.org/abs/1302.6989>: §2.4 (Gaussian priors), the random series (2.8)–(2.9) with i.i.d. standard normal $\xi_j$, Theorem 2.10 (the partial sums are Cauchy in $L^2_{\mathbb{P}}(\Omega; H^t)$; the case $t = 0$ with $\sum_j \gamma_j^2 < \infty$ is the same computation) and Remarks 2.11 (the series generates a mean-zero Gaussian measure, is the Karhunen–Loève expansion, the covariance operator (2.14)–(2.15) and the computation of its eigenpairs $C\varphi_k = \gamma_k^2 \varphi_k$).
