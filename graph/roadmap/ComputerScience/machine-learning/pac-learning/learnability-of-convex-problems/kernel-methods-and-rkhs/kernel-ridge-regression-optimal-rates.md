# Caponnetto-De Vito optimal rates for regularized least squares

For kernel ridge regression with eigenvalue decay $i^{-b}$ and source condition of order $c \in (1,2]$, the regularization $\lambda_n = n^{-b/(bc+1)}$ achieves risk $n^{-bc/(bc+1)}$ with high probability, which is minimax optimal.

Let $\rho$ be a distribution on $X \times \mathbb{R}$ with $X$ a Polish space, regression function $f_\rho(x) = \mathbb{E}[Y \mid X = x]$, $K$ a bounded measurable kernel with RKHS $\mathcal{H}$ and integral operator $T$ on $L^2(\rho_X)$ with eigenvalues $\mu_i$. For $b > 1$, $c \in (1, 2]$ and fixed positive constants $\beta, R, M, \Sigma$, let $\mathcal{P}(b, c)$ be the distributions with $\mu_i \le \beta i^{-b}$, $f_\rho = T^{(c-1)/2}g$ with $g \in \mathcal{H}$, $\|g\|_{\mathcal{H}} \le R$, and noise satisfying $\mathbb{E}[|Y - f_\rho(X)|^m \mid X] \le \frac12 m!\,M^{m-2}\Sigma^2$ for all integers $m \ge 2$. From $n$ i.i.d. samples, the estimator is $\hat f_\lambda = \arg\min_{f \in \mathcal{H}}\frac1n\sum_i(f(x_i) - y_i)^2 + \lambda\|f\|_{\mathcal{H}}^2$ and its risk is $\mathcal{E}(\hat f_\lambda) = \mathbb{E}\big[(\hat f_\lambda(X) - f_\rho(X))^2 \mid \text{sample}\big]$.

**Theorem (Caponnetto-De Vito).** (i) There is $C$ depending only on the class parameters such that for every $\tau \ge 1$ there is $n_0(\tau)$ with the following property: for all $n \ge n_0(\tau)$, $\lambda_n = n^{-b/(bc+1)}$ and $\rho \in \mathcal{P}(b, c)$, with probability at least $1 - e^{-\tau}$, $\mathcal{E}(\hat f_{\lambda_n}) \le C\tau^2 n^{-bc/(bc+1)}$. (ii) Suppose in addition that $\mathcal{P}(b, c)$ is nonempty and restricted to laws with $\mu_i \ge \alpha i^{-b}$ for some $\alpha > 0$, and that the noise class contains Gaussian noise of variance $\Sigma^2$. Then the minimax risk over $\mathcal{P}(b, c)$ is bounded below by a constant times $n^{-bc/(bc+1)}$, so (i) is minimax optimal. The endpoint $c = 1$ requires a separate logarithmic adjustment and is not stated here.

## Expansion

The analysis writes $\hat f_\lambda = (T_n + \lambda)^{-1} \hat g_n$ with empirical covariance $T_n$ and decomposes the error into approximation $\|T^{1/2}(f_\lambda - f_\rho)\| \lesssim \lambda^{c/2}$ and estimation terms controlled by concentration of Hilbert-Schmidt operators (Bernstein's inequality in Hilbert spaces) and the effective dimension $\mathcal{N}(\lambda) = \operatorname{tr}(T(T+\lambda)^{-1}) \lesssim \lambda^{-1/b}$. Balancing gives the rate; the lower bound uses Fano's method on a packing built from eigenfunctions. A good expansion adds pages for the effective dimension, operator Bernstein inequalities and the eigenfunction packing.

## Depends on

- [Kernel ridge regression = GBLUP = RR-BLUP](../../../supervised-learning/kernel-ridge-regression-and-gblup/kernel-ridge-fit-eq-mul-vec-ridge-estima.md)
- [Spectral theorem for compact normal operators](../../../../../Analysis/operator-theory/spectral-theory/compact-normal-hilbert-basis.md)

## Proof depends on

- [Dimension-free effective regularization in ridge and kernel ridge regression](../../../supervised-learning/effective-ranks-and-benign-overfitting/proportional-random-features-and-kernel-asymptotics/krr-effective-regularization-equivalent-ridge.md)
- [Fano minimax lower bound for estimation over a separated packing](../../../../../Probability/statistical-estimation/minimax-lower-bounds/fano-and-two-point-minimax-rates/fano-minimax-risk-lower-bound.md)
- [Learnability by ridge regression](../../../supervised-learning/regularized-loss-minimization-and-sgd/ridge-regression-learnability.md)

## Sources

- Andrea Caponnetto, Ernesto De Vito, *Optimal rates for the regularized least-squares algorithm*, Foundations of Computational Mathematics 7(3) (2007), Theorems 1 and 2 (upper and minimax lower bounds for regularized least squares). <https://doi.org/10.1007/s10208-006-0196-8>
