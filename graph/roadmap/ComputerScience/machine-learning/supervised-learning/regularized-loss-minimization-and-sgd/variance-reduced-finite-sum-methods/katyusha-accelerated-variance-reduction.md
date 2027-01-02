# Katyusha: accelerated variance reduction with optimal complexity

Katyusha combines variance reduction with Nesterov momentum and a negative momentum toward the snapshot, attaining the optimal complexity of order (n + sqrt(nL/sigma)) log(1/epsilon) for strongly convex finite sums.

**Theorem (Katyusha).** Let $F(x) = f(x) + \psi(x)$ on $\mathbb{R}^d$ with $f = \frac1n \sum_{i=1}^n f_i$, each $f_i$ convex and $L$-smooth, $L > 0$, and $\psi$ proper, closed and $\sigma$-strongly convex with $\sigma > 0$; let $x^*$ minimize $F$. Katyusha$(x_0, S, \sigma, L)$ sets $m = 2n$, $\tau_2 = \frac12$, $\tau_1 = \min\{ \sqrt{m\sigma / (3L)}, \frac12 \}$, $\alpha = 1/(3 \tau_1 L)$ and $y_0 = z_0 = \tilde x^0 = x_0$, and for $s = 0, \dots, S-1$ computes $\mu^s = \nabla f(\tilde x^s)$ and, for $j = 0, \dots, m-1$ with $k = sm + j$ and a fresh $i$ uniform in $\{1, \dots, n\}$, independent of the past:

$$
x_{k+1} = \tau_1 z_k + \tau_2 \tilde x^s + (1 - \tau_1 - \tau_2) y_k, \qquad \tilde\nabla_{k+1} = \mu^s + \nabla f_i(x_{k+1}) - \nabla f_i(\tilde x^s),
$$

$$
z_{k+1} = \operatorname*{arg\,min}_z \Bigl\{ \frac{1}{2\alpha} \|z - z_k\|^2 + \langle \tilde\nabla_{k+1}, z \rangle + \psi(z) \Bigr\}, \qquad y_{k+1} = \operatorname*{arg\,min}_y \Bigl\{ \frac{3L}{2} \|y - x_{k+1}\|^2 + \langle \tilde\nabla_{k+1}, y \rangle + \psi(y) \Bigr\},
$$

then sets $\tilde x^{s+1} = \bigl( \sum_{j=0}^{m-1} (1 + \alpha\sigma)^j \bigr)^{-1} \sum_{j=0}^{m-1} (1 + \alpha\sigma)^j \, y_{sm+j+1}$, and returns $\tilde x^S$. Then

$$
\mathbb{E}\, F(\tilde x^S) - F(x^*) \le \begin{cases} O\bigl( (1 + \sqrt{\sigma / (3Lm)})^{-Sm} \bigr) \bigl( F(x_0) - F(x^*) \bigr), & \text{if } m\sigma/L \le 3/4, \\ O\bigl( 1.5^{-S} \bigr) \bigl( F(x_0) - F(x^*) \bigr), & \text{if } m\sigma/L > 3/4. \end{cases}
$$

Hence, for $0 < \varepsilon < F(x_0) - F(x^*)$, accuracy $\varepsilon$ in expectation costs $O\bigl( (n + \sqrt{nL/\sigma}) \log\frac{F(x_0) - F(x^*)}{\varepsilon} \bigr)$ stochastic gradient computations, counting $n$ for each full gradient; for $\varepsilon \ge F(x_0) - F(x^*)$ no iteration is needed. When $\psi$ is only convex, applying the source's adaptive regularization reduction to Katyusha gives $\mathbb{E} F(x) - F(x^*) \le \varepsilon$ after $O\bigl( n \log\frac{F(x_0) - F(x^*)}{\varepsilon} + \sqrt{nL/\varepsilon} \, \|x_0 - x^*\| \bigr)$ iterations.

## Expansion

The proof combines a one-iteration inequality for the coupled step with a variance bound showing that the variance of $\tilde\nabla_{k+1}$ is controlled by $f(\tilde x^s) - f(x_{k+1}) - \langle \nabla f(x_{k+1}), \tilde x^s - x_{k+1} \rangle$, which the negative momentum term $\tau_2 \tilde x^s$ cancels. Summing over an epoch with the weights $(1 + \alpha\sigma)^j$ used for the snapshot gives a geometric decrease of a potential. Pages needed: linear coupling of gradient and mirror steps, the variance-reduced estimator and its variance bound, the one-iteration inequality, the weighted epoch telescoping, and the reduction to the non-strongly convex case.

## Depends on

- [Nesterov's $O(1/k^2)$ rate for accelerated gradient descent](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/accelerated-gradient-methods/nesterov-accelerated-rate.md)

## Proof depends on

- [Nesterov's $O(1/k^2)$ rate for accelerated gradient descent](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/accelerated-gradient-methods/nesterov-accelerated-rate.md)

## Sources

- Z. Allen-Zhu, *Katyusha: the first direct acceleration of stochastic gradient methods*, Journal of Machine Learning Research 18(221), 1-51, 2018, Algorithm 1, Theorem 2.1 and Corollary 3.5, with numbering as in arXiv:1603.05953v6. [jmlr.org](https://jmlr.org/papers/v18/16-410.html)
