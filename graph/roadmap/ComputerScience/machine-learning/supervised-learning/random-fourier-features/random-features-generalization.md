# Generalization properties of learning with random features

Rudi and Rosasco showed that kernel ridge regression with random features attains the same learning rate as exact kernel ridge regression using only order square root of n times log n random features, and fewer under favorable conditions.

**Theorem (Rudi–Rosasco, 2017).** Let $X$ be a separable space, $\pi$ a probability measure on a space $\Omega$, and $\psi : X \times \Omega \to \mathbb{R}$ continuous in both variables with $|\psi(x, \omega)| \le \kappa$ for some $\kappa \ge 1$; let $K(x, x') = \int\psi(x, \omega)\psi(x', \omega)\,d\pi(\omega)$, with separable RKHS $\mathcal{H}$. Let $\rho$ be a distribution on $X \times \mathbb{R}$ with $|y| \le b$ almost surely, $\mathcal{E}(f) = \mathbb{E}_\rho(f(x) - y)^2$, and assume $f_{\mathcal{H}} \in \mathcal{H}$ with $\mathcal{E}(f_{\mathcal{H}}) = \inf_{f \in \mathcal{H}}\mathcal{E}(f)$. Let $\hat f_{\lambda, M}$ be ridge regression with regularization $\lambda$ over the span of $M$ random features $\psi(\cdot, \omega_j)$, $\omega_j$ i.i.d. from $\pi$, trained on $n$ i.i.d. samples from $\rho$. Let $L$ be the integral operator of $K$ on $L^2(\rho_X)$, $\mathcal{N}(\lambda) = \mathrm{tr}((L + \lambda I)^{-1}L)$ its effective dimension, and $\mathcal{F}_\infty(\lambda) = \sup_\omega\|(L + \lambda I)^{-1/2}\psi(\cdot, \omega)\|^2_{L^2(\rho_X)}$ the maximal leverage of a feature. Constants $c_0, c_1$ below do not depend on $n$ or $\delta$, and $n_0$ does not depend on $n$. For every $\delta \in (0, 1]$ and $n \ge n_0$:

1. (Theorem 1) With $\lambda = n^{-1/2}$ and $M = c_0\sqrt n\log\frac{108\kappa^2\sqrt n}{\delta}$, with probability at least $1 - \delta$, $\mathcal{E}(\hat f_{\lambda, M}) - \mathcal{E}(f_{\mathcal{H}}) \le c_1\log^2(18/\delta)/\sqrt n$.
2. (Theorem 2) If moreover $\mathcal{N}(\lambda) \le Q^2\lambda^{-\gamma}$ for all $\lambda > 0$ with $\gamma \in [0, 1]$ (capacity) and $f_{\mathcal{H}} = L^rg$ for some $g \in L^2(\rho_X)$ with $r \in [1/2, 1]$ (source), then with $\lambda = n^{-1/(2r+\gamma)}$ and $M = c_0n^{(1+\gamma(2r-1))/(2r+\gamma)}\log\frac{108\kappa^2n}{\delta}$, with probability at least $1 - \delta$, the excess risk is at most $c_1\log^2(18/\delta)\,n^{-2r/(2r+\gamma)}$, the rate of exact kernel ridge regression.
3. (Theorem 3) If in addition $\mathcal{F}_\infty(\lambda) \le F\lambda^{-\alpha}$ for all $\lambda > 0$ with $\alpha \in [0, 1]$ (compatibility), the same rate holds with $M = c_0n^{(\alpha+(1+\gamma-\alpha)(2r-1))/(2r+\gamma)}\log\frac{108\kappa^2n}{\delta}$ features.

## Expansion

Decompose the excess risk into the error of exact kernel ridge regression at the same $\lambda$ plus the error due to replacing the integral operator $L$ by its $M$-feature approximation $L_M$. The approximation is good once $\|(L + \lambda I)^{-1/2}(L - L_M)(L + \lambda I)^{-1/2}\| \le 1/2$, which, by a Bernstein inequality for sums of i.i.d. random operators, holds when $M$ is of order $\mathcal{F}_\infty(\lambda)\log(\cdot)$: the relevant quantity for i.i.d. features drawn from $\pi$ is the maximal leverage $\mathcal{F}_\infty(\lambda)$, not the effective dimension $\mathcal{N}(\lambda) \le \mathcal{F}_\infty(\lambda)$. (For a rank-one kernel with a bounded nonzero feature occurring with probability $q$, the effective dimension is constant while about $1/q$ features are needed even to see the nonzero one.) Since always $\mathcal{F}_\infty(\lambda) \le \kappa^2/\lambda$, the choice $\lambda = n^{-1/2}$ gives $M = O(\sqrt n\log n)$; the compatibility condition improves this in Theorem 3, and sizing by the effective dimension alone requires sampling features from a suitably reweighted distribution, which is not part of the statement.

Key unstated prerequisites needed before this node is ready for formalization:

- Random-feature representations of kernels and the associated finite-dimensional ridge regression.
- Integral operators, effective dimension, and source and capacity conditions.
- Bernstein inequalities for sums of random self-adjoint operators.

## Depends on

- [Random Fourier feature](fourier-feature.md)

## Proof depends on

- [Random Fourier feature](fourier-feature.md)
- [Dimension-free effective regularization in ridge and kernel ridge regression](../effective-ranks-and-benign-overfitting/proportional-random-features-and-kernel-asymptotics/krr-effective-regularization-equivalent-ridge.md)

## Sources

- A. Rudi and L. Rosasco, "Generalization properties of learning with random features", Advances in Neural Information Processing Systems 30 (2017), [proceedings.neurips.cc](https://proceedings.neurips.cc/paper_files/paper/2017/hash/61b1fb3f59e28c67f3925f3c79be81a1-Abstract.html) (Theorems 1, 2 and 3 with Assumptions 1 and 2 for the capacity, source and compatibility conditions, and Assumptions 3 and 4 for bounded continuous features, separability and the existence of $f_{\mathcal{H}}$).
