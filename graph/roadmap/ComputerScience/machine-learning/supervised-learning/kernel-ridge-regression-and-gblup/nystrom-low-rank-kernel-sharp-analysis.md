# Sharp analysis of low-rank kernel matrix approximations

Bach showed that the Nyström low-rank approximation of a kernel matrix, with a number of sampled columns proportional to the degrees of freedom of kernel ridge regression, preserves its prediction performance.

**Theorem (Bach, 2013).** Let $K \in \mathbb{R}^{n \times n}$ be symmetric positive semidefinite and nonzero (for $K = 0$ both estimates below are $0$ and coincide), $\lambda > 0$, $z \in \mathbb{R}^n$ a deterministic vector, and $\varepsilon \in \mathbb{R}^n$ a random vector with zero mean and isotropic covariance $\mathrm{Cov}(\varepsilon) = \sigma^2I_n$, $\sigma \ge 0$ (for example independent noise of common variance). Let $\hat z_K = (K + n\lambda I)^{-1}K(z + \varepsilon)$ be the kernel ridge (smoothed) estimate. Let $I$ be a uniformly random subset of $p$ indices in $\{1, \ldots, n\}$, independent of $\varepsilon$, let $L = K_{\cdot,I}(K_{I,I})^\dagger K_{I,\cdot}$ be the Nyström approximation, and $\hat z_L = (L + n\lambda I)^{-1}L(z + \varepsilon)$. Let $d = n\,\|\mathrm{diag}(K(K + n\lambda I)^{-1})\|_\infty$ (the maximal marginal degrees of freedom) and $R^2 = \|\mathrm{diag}(K)\|_\infty$. For every $\delta \in (0, 1]$ and every integer $p \le n$ with

$$
p \ge \frac{19\,d}{\delta}\,\ln\frac{n(1 + R^2/\lambda)^2}{\delta},
$$

one has

$$
\frac1n\,\mathbb{E}_I\,\mathbb{E}_\varepsilon\|\hat z_L - z\|^2 \le (1 + 4\delta)\,\frac1n\,\mathbb{E}_\varepsilon\|\hat z_K - z\|^2 .
$$

The source's Theorem 1 asserts the same conclusion under the weaker requirement $p > 32d/\delta + 2\log(nR^2/(\delta\lambda))$ and for an arbitrary finite noise covariance. Two steps of its proof fail. For correlated noise the averaged bound itself fails (for $n = 1000$, $p = n - 1$, $n\lambda = 1$, $\delta = 0.1$, a kernel supported on two coordinates with a tiny eigenvalue, noise $\pm u$ along its small eigenvector and $z = 0$, the single event that the omitted index is the first coordinate already contributes more than $10^8$ times the exact risk). And its bias step uses that $\gamma \mapsto \|(L_\gamma + n\lambda I)^{-1}z\|^2$ is nondecreasing for the regularized Nyström matrices $L_\gamma$ below, which is false: for $K = \begin{pmatrix} 42 & -5 & -32 \\ -5 & 1 & 3 \\ -32 & 3 & 43 \end{pmatrix}$ (leading minors $42, 17, 289$), $I = \{1, 2\}$, $n\lambda = 1$ and $z = (-4, -2, 1)$, the squared norm is $241691/29584 \approx 8.16965$ at $\gamma = 0$ and $2495918077/305515441 \approx 8.16953$ at $\gamma = 1/4$. The statement above is the version whose proof is checked below: isotropic noise, and a sample-size condition with the product $d \cdot \log$ rather than a sum. The guarantee is for the prediction risk averaged over the random choice of columns; no high-probability bound over $I$, and no bound for nonuniform (leverage-score) column sampling, is claimed here.

## Expansion

Write $a = n\lambda$, $K = \Phi\Phi^{\mathsf T}$ with $\Phi \in \mathbb{R}^{n \times n}$, and $f(x) = x^2/(x + a)^2$. For any positive semidefinite $X$ in place of $K$ the smoothed estimate satisfies $\hat z_X - z = -a(X + aI)^{-1}z + (X + aI)^{-1}X\varepsilon$, so

$$
\frac1n\mathbb{E}_\varepsilon\|\hat z_X - z\|^2 = \underbrace{\frac{a^2}{n}\|(X + aI)^{-1}z\|^2}_{\mathrm{bias}(X)} + \underbrace{\frac{\sigma^2}{n}\mathrm{tr}\,f(X)}_{\mathrm{var}(X)} .
$$

*Order.* For $\gamma \ge 0$ let $L_\gamma = K_{\cdot,I}(K_{I,I} + p\gamma I)^{-1}K_{I,\cdot}$ (with the pseudo-inverse at $\gamma = 0$, so $L_0 = L$). Then $L_\gamma = \Phi N_\gamma\Phi^{\mathsf T}$ with $0 \preceq N_\gamma \preceq N_0 \preceq I$, $N_0$ an orthogonal projection, hence $L_\gamma \preceq L \preceq K$.

*Variance, deterministic in $I$.* Since $f$ is nondecreasing on $[0, \infty)$ and $L \preceq K$, Weyl's inequalities give $\lambda_j(L) \le \lambda_j(K)$ for every $j$, hence $\mathrm{var}(L) \le \mathrm{var}(K)$. This uses $\mathrm{Cov}(\varepsilon) = \sigma^2I$; for a general covariance $C$ the quantity $\mathrm{tr}(Cf(X))$ is not monotone in $X$, because $f$ is not operator monotone.

*Bias, deterministic in $I$.* Let $\tau_I = \lambda_{\max}(K - L) \ge 0$. The resolvent identity $(L + aI)^{-1} - (K + aI)^{-1} = (L + aI)^{-1}(K - L)(K + aI)^{-1}$ and $\|(L + aI)^{-1}\| \le 1/a$ give $\|(L + aI)^{-1}z\| \le (1 + \tau_I/a)\|(K + aI)^{-1}z\|$, so $\mathrm{bias}(L) \le (1 + \tau_I/a)^2\,\mathrm{bias}(K)$. Always $\tau_I \le \lambda_{\max}(K) \le \mathrm{tr}\,K \le nR^2$, so the factor is at most $(1 + R^2/\lambda)^2$.

*Good event.* Let $\gamma = \delta\lambda/2$, $\Psi = \Phi(\Phi^{\mathsf T}\Phi/n + \gamma I)^{-1/2}$ with rows $\psi_i$, and $t = 1/2$. As in the source, if $\lambda_{\max}(\Psi^{\mathsf T}\Psi/n - \Psi_I^{\mathsf T}\Psi_I/p) \le t$ then $K - L_\gamma \preceq \frac{n\gamma}{1 - t}I = n\delta\lambda\,I$, hence $\tau_I \le \delta a$ because $K - L \preceq K - L_\gamma$, and $\mathrm{bias}(L) \le (1 + \delta)^2\mathrm{bias}(K) \le (1 + 3\delta)\,\mathrm{bias}(K)$. Here $\|\psi_i\|^2 = n[K(K + n\gamma I)^{-1}]_{ii} \le d_\gamma := n\|\mathrm{diag}(K(K + n\gamma I)^{-1})\|_\infty$, and since $\gamma \le \lambda$, $K(K + n\gamma I)^{-1} \preceq (\lambda/\gamma)K(K + n\lambda I)^{-1}$ as functions of $K$, so $d_\gamma \le 2d/\delta$; moreover $\Psi^{\mathsf T}\Psi/n \preceq I$.

*Bad event.* $\Psi_I^{\mathsf T}\Psi_I/p$ is the average of $p$ rank-one matrices $\psi_i\psi_i^{\mathsf T}$ sampled uniformly without replacement, with mean $\Psi^{\mathsf T}\Psi/n$. The summands $Y_i = (\mathbb{E} - \mathrm{id})\psi_i\psi_i^{\mathsf T}/p$ have $\lambda_{\max}(Y_i) \le d_\gamma/p$ and total variance at most $d_\gamma/p$, so the matrix Bernstein inequality, which holds for sampling without replacement by the Gross–Nesme comparison of the trace moment generating functions, bounds the probability of the complement of the good event by $n\exp\bigl(-pt^2/(2d_\gamma(1 + t/3))\bigr) = n\exp(-3p/(28d_\gamma)) \le n\exp(-3p\delta/(56d))$. The condition on $p$ (with $19 \ge 56/3$) makes this at most $\delta/(1 + R^2/\lambda)^2$.

*Averaging.* $\mathbb{E}_I\,\mathrm{bias}(L) \le \bigl[(1 + 3\delta) + \Pr(\text{bad})\,(1 + R^2/\lambda)^2\bigr]\mathrm{bias}(K) \le (1 + 4\delta)\,\mathrm{bias}(K)$, and $\mathbb{E}_I\,\mathrm{var}(L) \le \mathrm{var}(K)$; adding them gives the theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- Degrees of freedom and ridge leverage scores of a kernel matrix, and the Loewner order between the Nyström matrices $L_\gamma \preceq L \preceq K$.
- Bias–variance decomposition of fixed-design kernel ridge regression, Weyl's eigenvalue inequalities, and the resolvent identity.
- The matrix Bernstein inequality for uniform sampling without replacement (via the Gross–Nesme comparison).

## Depends on

- [Dimension-free effective regularization in ridge and kernel ridge regression](../effective-ranks-and-benign-overfitting/proportional-random-features-and-kernel-asymptotics/krr-effective-regularization-equivalent-ridge.md)

## Proof depends on

- [Dimension-free effective regularization in ridge and kernel ridge regression](../effective-ranks-and-benign-overfitting/proportional-random-features-and-kernel-asymptotics/krr-effective-regularization-equivalent-ridge.md)

## Sources

- F. Bach, "Sharp analysis of low-rank kernel matrix approximations", Proceedings of the 26th Annual Conference on Learning Theory (COLT 2013), PMLR 30, 185–209, [proceedings.mlr.press](https://proceedings.mlr.press/v30/Bach13.html) (Theorem 1, the bound averaged over uniformly sampled columns, with the sample-size condition (6) and the relative risk bound (7); the proof in Appendix B).
