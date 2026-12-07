# Separating hyperplane connects negative preimage

This page concerns a real polynomial in several variables, restricted to the positive orthant. It asks when the set of points where the polynomial is negative is path connected, and what the closure of that set is, in terms of the exponents of the monomials with positive and with negative coefficients.

**Setting.** Write a polynomial $f : \mathbb{R}^k_{>0} \to \mathbb{R}$ as $f(x) = \sum_{\alpha} c_\alpha x^\alpha$, with exponent vectors $\alpha \in \mathbb{Z}^k_{\ge 0}$, real coefficients $c_\alpha$ and $x^\alpha = x_1^{\alpha_1} \cdots x_k^{\alpha_k}$. The set $\sigma_+(f)$ contains the exponents with positive coefficient, and $\sigma_-(f)$ the exponents with negative coefficient. For $v \in \mathbb{R}^k$, $v \cdot \alpha$ is the dot product. The set $f^{-1}(\mathbb{R}_{<0})$ contains the points $x \in \mathbb{R}^k_{>0}$ with $f(x) < 0$, and $f^{-1}(\mathbb{R}_{\le 0})$ the points with $f(x) \le 0$.

**Theorem.** Let $f : \mathbb{R}^k_{>0} \to \mathbb{R}$ be a polynomial with positive-coefficient exponents $\sigma_+(f)$ and negative-coefficient exponents $\sigma_-(f)$. If there is a strict separating hyperplane, i.e. $(v, a) \in \mathbb{R}^{k+1}$ with $v \cdot \alpha \le a$ for all $\alpha \in \sigma_+(f)$, $v \cdot \beta \ge a$ for all $\beta \in \sigma_-(f)$ and $\sum_{\beta \in \sigma_-(f)} (v \cdot \beta - a) > 0$, then $f^{-1}(\mathbb{R}_{<0})$ is path connected and its closure is $f^{-1}(\mathbb{R}_{\le 0})$.

## Expansion

A strict separating hyperplane lets one deform any negative point along monomial curves $t \mapsto t^{v}$ (here $t^v = (t^{v_1}, \dots, t^{v_k})$ for $t > 0$) toward a region where negative monomials dominate, joining all points of the negative set. Checking the hyperplane is a linear program, so the method is fully computational.

## Sources

- M. L. Telek, E. Feliu, "Topological descriptors of the parameter region of multistationarity: Deciding upon connectivity", PLoS Computational Biology 19 (2023) e1010970, Theorem 3, <https://doi.org/10.1371/journal.pcbi.1010970> (PMC10075486).
