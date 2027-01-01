# Convergence of the subgradient method

Let $f : E \to \mathbb{R}$ on a real inner product space, let $B, D \in \mathbb{R}$ and $t \ge 1$, and let $x_0, x_1, \dots$ satisfy $x_{k+1} = x_k - \gamma_k g_k$ for $k \lt t$ with $\gamma_k = D / (B \sqrt{k + 1})$, where for each $k \lt t$ the vector $g_k$ satisfies $\|g_k\| \le B$ and the subgradient inequality against $x^\star$, $f(x^\star) \ge f(x_k) + \langle g_k, x^\star - x_k \rangle$. If $\|x_0 - x^\star\| \le D$, then

$$
\min_{0 \le k \lt t} f(x_k) - f(x^\star) \le \frac{D B (2 + \log t)}{2 \sqrt{t}}.
$$

No positivity of $B$ or $D$ is assumed: both are nonnegative by the bounds, and if either vanishes then $x_0$ already satisfies the bound. The usual statement, in which $B, D > 0$ and every $g_k$ is a subgradient of $f$ at $x_k$, $f(y) \ge f(x_k) + \langle g_k, y - x_k \rangle$ for all $y$, with $\|g_k\| \le B$, is the special case. For a convex $B$-Lipschitz function with a minimizer $x^\star$, every subgradient has norm at most $B$, which is the setting of the source. Proof: $\|x_{k+1} - x^\star\|^2 \le \|x_k - x^\star\|^2 - 2 \gamma_k (f(x_k) - f(x^\star)) + \gamma_k^2 B^2$; summing, $\sum_{k \lt t} \gamma_k (f(x_k) - f(x^\star)) \le \frac{D^2}{2} + \frac{B^2}{2} \sum_{k \lt t} \gamma_k^2$, with $\sum_{k \lt t} \gamma_k^2 \le (D/B)^2 (1 + \log t)$ by the bound on harmonic numbers and $\sum_{k \lt t} \gamma_k \ge D \sqrt{t} / B$; the smallest gap is at most the weighted average.

Up to the logarithm, the rate $D B / \sqrt{t}$ cannot be improved by any black-box method that queries values and subgradients as long as the number of steps stays below the dimension: for convex $L$-Lipschitz functions on a Euclidean ball of radius $R$ in $\mathbb{R}^d$, solving every such problem to accuracy $\epsilon$ takes at least of order $\min[d, L^2R^2/\epsilon^2]$ steps (Nemirovski and Yudin, 1983). With more steps than the dimension, dimension-dependent methods can do better. In expectation $D B/\sqrt{t}$ is also the rate of stochastic gradient descent; it matches the $1/\sqrt{n}$ estimation error of empirical risk minimization, so that one pass of stochastic gradient over $n$ examples suffices statistically.

## Background

- [Convergence of stochastic gradient descent](integral-sgd-average-sub-le.md): background, the stochastic version, with unbiased stochastic subgradients.
- [Sublinear rate of gradient descent for smooth convex functions](gradient-descent-convex-sublinear-rate.md): background, the faster $O(1/t)$ rate under smoothness.

## Sources

- F. Bach, *Learning Theory from First Principles*, MIT Press (2024); author PDF at <https://www.di.ens.fr/~fbach/ltfp_book.pdf>, Section 5.3, Proposition 5.6 (stated for convex $B$-Lipschitz functions on $\mathbb{R}^d$ with a minimizer at distance at most $D$ from the initial point; it is a special case of the statement above, which keeps only the subgradient inequality at the first $t$ iterates against $x^\star$, the bounds on those subgradients and the initial distance).
- A. Juditsky and A. Nemirovski, *First order methods for nonsmooth convex large-scale optimization, I: general purpose methods*, in S. Sra, S. Nowozin and S. J. Wright (eds.), *Optimization for Machine Learning*, MIT Press (2011); author PDF at <https://www2.isye.gatech.edu/~nemirovs/MLOptChapterI.pdf>, Section 5.1, example (a): the lower complexity bound of information-based complexity theory (A. S. Nemirovsky and D. B. Yudin, *Problem Complexity and Method Efficiency in Optimization*, Wiley, 1983).
