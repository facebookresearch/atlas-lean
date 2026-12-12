# Optimal rates for regularized least-squares (kernel ridge regression)

Caponnetto and De Vito determined the minimax rate of kernel ridge regression under source and capacity conditions, showing that regularized least squares with a suitably tuned ridge parameter attains it.

**Theorem (Caponnetto–De Vito, 2007).** Let $\mathcal{H}$ be a separable reproducing kernel Hilbert space on a measurable space $X$ with bounded measurable kernel $K$, $\sup_x K(x, x) \le \kappa^2$, and let $\rho$ be a probability measure on $X \times \mathbb{R}$ with marginal $\rho_X$ and regression function $f_\rho(x) = \mathbb{E}[Y \mid X = x]$. Let $T = \mathbb{E}_{\rho_X}[K_x \otimes K_x]$ be the covariance operator on $\mathcal{H}$. For parameters $M, \Sigma, R > 0$, $1 \le c \le 2$ and $b > 1$, let $\mathcal{P}(b, c)$ be the class of such $\rho$ for which: (i) $\mathbb{E}\bigl[e^{|Y - f_{\mathcal{H}}(X)|/M} - \frac{|Y - f_{\mathcal{H}}(X)|}{M} - 1 \bigm| X\bigr] \le \frac{\Sigma^2}{2M^2}$ almost surely, for a minimizer $f_{\mathcal{H}} \in \mathcal{H}$ of the expected square loss over $\mathcal{H}$; (ii) $f_{\mathcal{H}} = T^{(c-1)/2}g$ with $\|g\|_{\mathcal{H}} \le R$ (source condition); (iii) the eigenvalues of $T$ satisfy $\beta \le i^b\lambda_i \le \alpha$ for fixed $0 < \beta \le \alpha$ (capacity condition). For $1 < c \le 2$, the regularized least-squares estimator $f_{\lambda, n} = \arg\min_{f \in \mathcal{H}}\frac1n\sum_{i=1}^n(f(x_i) - y_i)^2 + \lambda\|f\|^2_{\mathcal{H}}$ with $\lambda_n = n^{-b/(bc+1)}$ satisfies, for every $0 < \eta < 1$ and all $n$ exceeding a threshold depending on $\eta$ and the class parameters,

$$
\mathcal{E}(f_{\lambda_n, n}) - \mathcal{E}(f_{\mathcal{H}}) \le C\left(\ln\frac6\eta\right)^2 n^{-\frac{bc}{bc+1}}
$$

with probability at least $1 - \eta$, uniformly over $\mathcal{P}(b, c)$, where $\mathcal{E}$ is the expected square loss and $C$ depends only on the class parameters; and no estimator achieves a faster rate than $n^{-bc/(bc+1)}$ uniformly over $\mathcal{P}(b, c)$. (The endpoint $c = 1$ requires a modified, logarithmically corrected analysis in the source.)

## Expansion

Write $f_{\lambda, n} - f_{\mathcal{H}}$ through the empirical covariance operator $T_n$ as $(T_n + \lambda)^{-1}(g_n - T_nf_{\mathcal{H}}) + [(T_n + \lambda)^{-1}T_n - I]f_{\mathcal{H}}$, where $g_n$ is the empirical cross-covariance. The approximation error $\|T^{1/2}(T + \lambda)^{-1}\lambda f_{\mathcal{H}}\|^2$ is at most $\lambda^cR^2$ by the source condition. The estimation error is controlled by Bernstein inequalities for Hilbert-space-valued random variables, giving a variance term proportional to the effective dimension $\mathcal{N}(\lambda) = \mathrm{tr}(T(T + \lambda)^{-1}) = O(\lambda^{-1/b})$ divided by $n$, together with a concentration bound for $\|(T + \lambda)^{-1/2}(T - T_n)(T + \lambda)^{-1/2}\|$ that requires $n$ larger than a threshold of order $\mathcal{N}(\lambda)\ln(1/\eta)/\lambda$-type quantities. Balancing $\lambda^c$ with $\lambda^{-1/b}/n$ gives $\lambda_n$ and the rate. The lower bound uses a Fano-type argument over a packing of functions in the source-condition ball. (A later published correction adjusted constants in the effective-dimension estimate without changing the rate.)

Key unstated prerequisites needed before this node is ready for formalization:

- Covariance operators of RKHS-valued random variables, source and capacity conditions, and the effective dimension.
- Bernstein-type concentration inequalities in Hilbert spaces.
- Fano's method over packings of RKHS balls for minimax lower bounds.

## Depends on

- [Dimension-free effective regularization in ridge and kernel ridge regression](../effective-ranks-and-benign-overfitting/proportional-random-features-and-kernel-asymptotics/krr-effective-regularization-equivalent-ridge.md)

## Proof depends on

- [Dimension-free effective regularization in ridge and kernel ridge regression](../effective-ranks-and-benign-overfitting/proportional-random-features-and-kernel-asymptotics/krr-effective-regularization-equivalent-ridge.md)

## Sources

- A. Caponnetto and E. De Vito, "Optimal rates for the regularized least-squares algorithm", Foundations of Computational Mathematics 7(3) (2007), 331–368, [doi:10.1007/s10208-006-0196-8](https://doi.org/10.1007/s10208-006-0196-8) (main upper-bound theorem for $c > 1$ and the minimax lower bound).
