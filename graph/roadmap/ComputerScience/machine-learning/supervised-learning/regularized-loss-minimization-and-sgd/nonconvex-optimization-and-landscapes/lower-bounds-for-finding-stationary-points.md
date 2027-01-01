# Lower bounds for finding stationary points with deterministic first-order oracles

Every algorithm with access to exact derivatives needs $\Omega(\varepsilon^{-2})$ gradient queries to find an $\varepsilon$-stationary point of a function with Lipschitz gradient, so gradient descent is worst-case optimal.

**Theorem (lower bounds for finding stationary points).** For $p \ge 1$ let $\mathcal{F}_p(\Delta, L_p)$ be the class of functions $f : \mathbb{R}^d \to \mathbb{R}$, in any dimension $d$, with $f(0) - \inf f \le \Delta$ and $L_p$-Lipschitz $p$-th derivative. Consider algorithms that query, at each iterate, all derivatives of $f$ up to order $p$ (or any finite order). There are constants $c_p > 0$ depending only on $p$ such that for every $\varepsilon > 0$ small enough, every deterministic algorithm, and every randomized algorithm that is to succeed with probability at least $\frac12$ (in sufficiently high dimension), needs in the worst case at least

$$
c_p \, \Delta \, L_p^{1/p} \, \varepsilon^{-(p+1)/p}
$$

queries before producing an iterate $x$ with $\|\nabla f(x)\| \le \varepsilon$. For $p = 1$ this is $\Omega(\Delta L_1 \varepsilon^{-2})$, attained by gradient descent; for $p = 2$ it is $\Omega(\Delta L_2^{1/2} \varepsilon^{-3/2})$, attained by cubic-regularized Newton.

## Expansion

The hard instance is a zero-chain function $\bar f_T(x) = -\Psi(1)\Phi(x_1) + \sum_{i=2}^T [\Psi(-x_{i-1})\Phi(-x_i) - \Psi(x_{i-1})\Phi(x_i)]$ built from smooth bump functions, which has large gradient at every point whose last coordinate $x_T$ is near zero, while the derivative queries of a zero-respecting method reveal only one new coordinate at a time; rescaling fixes $\Delta$ and $L_p$. For randomized algorithms, a random orthogonal embedding into a much higher dimension hides the chain. Pages needed: the zero-chain construction and its derivative bounds, the large-gradient property, zero-respecting algorithms and their progress bound, and the random-rotation argument.

## Depends on

- [Nesterov's worst function in the world](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/lower-complexity-bounds-for-first-order-methods/worst-function.md)

## Proof depends on

- [Nesterov's worst function in the world](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/lower-complexity-bounds-for-first-order-methods/worst-function.md)

## Sources

- Y. Carmon, J. C. Duchi, O. Hinder and A. Sidford, *Lower bounds for finding stationary points I*, Mathematical Programming 184, 71-120, 2020, Theorems 1, 2 and 3, with numbering as in arXiv:1710.11606v3. <https://doi.org/10.1007/s10107-019-01406-y>
