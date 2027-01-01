# Polyak–Łojasiewicz and quadratic-growth conditions

For $\mu > 0$, a differentiable lower-bounded function $f : \mathbb{R}^d \to \mathbb{R}$ with nonempty global minimizer set satisfies the $\mu$-Polyak–Łojasiewicz condition if $\|\nabla f(x)\|^2 \ge 2\mu(f(x) - f^*)$ everywhere, without requiring convexity.

Let $d \in \mathbb{N}$ and let $f : \mathbb{R}^d \to \mathbb{R}$ be differentiable with nonempty global minimizer set $X^* = \arg\min_{x \in \mathbb{R}^d} f(x) = \{x \mid \forall y \in \mathbb{R}^d,\ f(x) \le f(y)\}$ and optimal value $f^* = \inf_{x \in \mathbb{R}^d} f(x)$, and let $\mu > 0$.

1. **Global Polyak–Łojasiewicz (PL) condition.** The function $f$ satisfies the $\mu$-PL inequality on $\mathbb{R}^d$ if

$$
\frac{1}{2} \|\nabla f(x)\|^2 \ge \mu \bigl(f(x) - f^*\bigr) \qquad \text{for all } x \in \mathbb{R}^d.
$$

2. **Local** $\mu$-**PL condition**. Given a nonempty subset $U \subseteq \mathbb{R}^d$ with $\inf_{x \in U} f(x) = f^*$, $f$ satisfies the $\mu$-PL inequality on $U$ if $\frac{1}{2}\|\nabla f(x)\|^2 \ge \mu (f(x) - f^*)$ for all $x \in U$.

3. **Quadratic growth (QG).** The function $f$ satisfies $\mu$-quadratic growth if

$$
f(x) - f^* \ge \frac{\mu}{2} \operatorname{dist}(x, X^*)^2 \qquad \text{for all } x \in \mathbb{R}^d,
$$

where $\operatorname{dist}(x, X^*) = \inf_{x^* \in X^*} \|x - x^*\|$.

Neither condition requires $f$ to be convex.

## Background

- [Linear convergence of gradient descent under the Polyak–Łojasiewicz inequality](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/linear-convergence-under-the-polyak-lojasiewicz-inequality.md): linear convergence of gradient descent under the Polyak–Łojasiewicz inequality

## Sources

Polyak is cited for global PL, and Karimi, Nutini and Schmidt for global PL and quadratic growth; the restriction to a nonempty set `U` with `inf_U f = f*` is an adaptation here.

- B. T. Polyak, *Gradient methods for the minimisation of functionals*, USSR Computational Mathematics and Mathematical Physics 3(4) (1963), 864–878, Section 2. <https://doi.org/10.1016/0041-5553(63)90382-3>
- H. Karimi, J. Nutini, and M. Schmidt, *Linear convergence of gradient and proximal-gradient methods under the Polyak–Łojasiewicz condition*, ECML PKDD 2016, LNCS 9851, 795–811, Section 2 and Appendix A. <https://doi.org/10.1007/978-3-319-46128-1_50>
