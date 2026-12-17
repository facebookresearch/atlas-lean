# Convergence of SGD under the Polyak–Łojasiewicz inequality

Under $L$-smoothness, the $\mu$-PL inequality, and bounded second moment $C^2$ of stochastic gradients, constant-step SGD converges linearly to an $O(\gamma L C^2 / \mu)$ neighborhood while the diminishing step schedule of part 2 achieves an $O(1/k)$ rate.

Let $f : \mathbb{R}^d \to \mathbb{R}$ be differentiable with $L$-Lipschitz gradient ($L > 0$), finite global minimum $f^*$, and $\mu$-Polyak–Łojasiewicz constant $\mu \in (0, L]$. Suppose the stochastic gradient iterates $x_{k+1} = x_k - \gamma_k g_k$ satisfy $\mathbb{E}[g_k \mid x_k] = \nabla f(x_k)$ and uniformly bounded second moment $\mathbb{E}[\|g_k\|_2^2 \mid x_k] \le C^2 < \infty$ for all $k \ge 0$.

1. **Constant step size.** If $\gamma_k \equiv \gamma$ satisfies $0 < \gamma < 1 / (2 \mu)$, then for every $k \ge 0$,

    $$
    \mathbb{E}[f(x_k) - f^*] \le (1 - 2 \mu \gamma)^k \bigl(f(x_0) - f^*\bigr) + \frac{L C^2 \gamma}{4 \mu}.
    $$

2. **Diminishing step size.** If $\gamma_k = \frac{2k + 1}{2 \mu (k + 1)^2}$ for all $k \ge 0$, then for every $k \ge 1$,

    $$
    \mathbb{E}[f(x_k) - f^*] \le \frac{L C^2}{2 \mu^2 k}.
    $$

## Depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/gradient-descent/gradient-descent-descent-lemma.md)
- [Pointwise unbiased stochastic gradient oracle](../../../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/gradient-descent/nonconvex-stochastic-gradients/pointwise-unbiased-stochastic-gradient-oracle.md)
- [Polyak–Łojasiewicz and quadratic-growth conditions](polyak-lojasiewicz-condition.md)

## Proof depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/gradient-descent/gradient-descent-descent-lemma.md)
- [Linear convergence of gradient descent under the Polyak–Łojasiewicz inequality](../../../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/gradient-descent/linear-convergence-under-the-polyak-lojasiewicz-inequality.md)
- [Pointwise unbiased stochastic gradient oracle](../../../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/gradient-descent/nonconvex-stochastic-gradients/pointwise-unbiased-stochastic-gradient-oracle.md)
- [Polyak–Łojasiewicz and quadratic-growth conditions](polyak-lojasiewicz-condition.md)

## Sources

- H. Karimi, J. Nutini, and M. Schmidt, *Linear convergence of gradient and proximal-gradient methods under the Polyak–Łojasiewicz condition*, ECML PKDD 2016, LNCS 9851, 795–811, Theorem 4. <https://doi.org/10.1007/978-3-319-46128-1_50>
