# Weinberger's spreading-speed theorem for order-preserving recursions (integro-difference population models)

Order-preserving integro-difference models $u_{n+1} = k * g(u_n)$ have a spreading speed $c^*$ that is linearly determined by the kernel's moment generating function, with the infimum taken over the whole interval where that function is finite.

Let $k \ge 0$ be an even probability density on $\mathbb{R}$ with $M(s) = \int_{\mathbb{R}} e^{sx}k(x)\,dx$ and $\bar s = \sup\{s > 0 : M(s) < \infty\} \in (0, \infty]$, so that $M$ is finite on $(0, \bar s)$. Let $\beta > 0$ and $g \in C([0, \beta])$ be nondecreasing with $g(0) = 0$, $g(\beta) = \beta$, $u < g(u) \le g'(0)u$ for $0 < u < \beta$, $g$ differentiable at $0$ and $g'(0) > 1$. Consider $u_{n+1}(x) = \int_{\mathbb{R}} k(x - y)\,g(u_n(y))\,dy$ with $u_0$ measurable, $0 \le u_0 \le \beta$, compactly supported and not almost everywhere zero.

**Theorem (Weinberger 1982).** Under the hypotheses above, with

$$
c^* = \inf_{0 < s < \bar s} \frac{1}{s}\log\left( g'(0)M(s) \right) \in (0, \infty),
$$

for every $\varepsilon \in (0, c^*)$ we have $\lim_{n \to \infty} \sup_{\lvert x\rvert \ge n(c^* + \varepsilon)} u_n(x) = 0$ and $\lim_{n \to \infty} \inf_{\lvert x\rvert \le n(c^* - \varepsilon)} u_n(x) = \beta$. Taking the infimum over a smaller interval would in general change its value (for a Gaussian kernel the minimizer is an interior point), so the whole interval of finite moments is used. Travelling waves $u_n(x) = W(x - nc)$ connecting $\beta$ to $0$ exist exactly for $c \ge c^*$.

## Depends on

None.

## Proof depends on

- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Order-preserving recursions and the truncated-step construction of the spreading speed
2. Compactness of the iterates and the inner and outer spreading statements
3. Linear determinacy of the speed through the moment generating function and existence of waves for c >= c*

## Sources

- [H. F. Weinberger, *Long-Time Behavior of a Class of Biological Models*, SIAM J. Math. Anal. 13 (1982), 353-396](https://doi.org/10.1137/0513028)
