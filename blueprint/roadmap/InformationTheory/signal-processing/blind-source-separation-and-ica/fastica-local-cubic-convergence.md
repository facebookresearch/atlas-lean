# Local stability and cubic convergence of one-unit FastICA

Around any independent component whose contrast stability constant is nonzero, the one-unit FastICA fixed-point iteration converges quadratically in general and cubically whenever either the contrast is quartic (kurtosis) or the sources and odd nonlinearity are symmetric.

**Theorem (Hyvärinen–Oja 1997; Hyvärinen 1999).** Let $Z = Q S$ be a whitened $d$-channel linear ICA mixture ($Q = [q_1, \dots, q_d] \in O(d)$) with mutually independent zero-mean unit-variance sources $S_1, \dots, S_d$. Let $G \in C^4(\mathbb{R})$ with $g = G'$ satisfy the regularity and moment conditions permitting third-order Taylor expansion under expectation, and fix an index $k \in \{1, \dots, d\}$ whose stability constant satisfies

$$
\gamma_k = \mathbb{E}\bigl[S_k\,g(S_k)\bigr] - \mathbb{E}\bigl[g'(S_k)\bigr] \ne 0.
$$

Let $u = Q^{\mathsf{T}} w \in S^{d-1}$ with $u_k = \sqrt{1 - \|\varepsilon\|_2^2}$ and transverse error $\varepsilon = (u_j)_{j \ne k}$, and let $\varepsilon^+$ denote the transverse error of $T(w)$ (up to the global sign $\operatorname{sgn}(\gamma_k)$). Then:

1. **Fixed point:** $F(q_k) = \gamma_k q_k$, so $T(q_k) = \operatorname{sgn}(\gamma_k) q_k$.
2. **General quadratic convergence:** As $\|\varepsilon\|_2 \to 0$, for every $j \ne k$,

$$
\varepsilon_j^+ = \frac{\mathbb{E}[g''(S_k)]\,\mathbb{E}[S_j^3]}{2\,\gamma_k}\,\varepsilon_j^2 + O(\|\varepsilon\|_2^3).
$$

3. **Cubic convergence:** Whenever $\mathbb{E}[g''(S_k)] = 0$ (which holds automatically for the kurtosis contrast $G(u) = u^4 / 4$, where $g''(u) = 6 u$ and $\mathbb{E}[S_k] = 0$, and also whenever $g$ is odd and $S_k$ is symmetrically distributed) or whenever $\mathbb{E}[S_j^3] = 0$ for all $j \ne k$, the quadratic term vanishes identically and

$$
\varepsilon_j^+ = \frac{\mathbb{E}[g'''(S_k)]\,\kappa_4(S_j)}{6\,\gamma_k}\,\varepsilon_j^3 + O(\|\varepsilon\|_2^4),
$$

giving local cubic convergence $\|\varepsilon^+\|_2 = O(\|\varepsilon\|_2^3)$. For $G(u) = u^4 / 4$ ($\gamma_k = \kappa_4(S_k) \ne 0$, $g''' \equiv 6$), this reduces to the cubic convergence law $\varepsilon_j^+ = (\kappa_4(S_j) / \kappa_4(S_k))\,\varepsilon_j^3 + O(\|\varepsilon\|_2^4)$.

**Proof sketch.** Working in source coordinates $Z = S$ ($Q = I_d$), expand $g(u^{\mathsf{T}} S) = g(S_k + \delta)$ with $\delta = \sum_{j \ne k} \varepsilon_j S_j - \frac{1}{2}\|\varepsilon\|_2^2 S_k + O(\|\varepsilon\|_2^4)$ to third order in $\varepsilon$. Because the sources are independent with zero mean and unit variance, the linear $O(\varepsilon_j)$ terms in $\mathbb{E}[S_j g(u^{\mathsf{T}} S)]$ and $\mathbb{E}[g'(u^{\mathsf{T}} S)]\varepsilon_j$ both equal $\mathbb{E}[g'(S_k)]\varepsilon_j$ and cancel identically, leaving the stated quadratic and cubic leading terms after dividing by $F_k(u) = \gamma_k + O(\|\varepsilon\|_2^2)$.

## Depends on

- [One-unit FastICA fixed-point iteration](fastica-one-unit-fixed-point-iteration.md)
- [Additivity and quartic homogeneity of the fourth-order cumulant](kurtosis-additivity-and-homogeneity.md)

## Proof depends on

- [One-unit FastICA fixed-point iteration](fastica-one-unit-fixed-point-iteration.md)
- [Additivity and quartic homogeneity of the fourth-order cumulant](kurtosis-additivity-and-homogeneity.md)

## Sources

- A. Hyvärinen, "Fast and robust fixed-point algorithms for independent component analysis", *IEEE Transactions on Neural Networks* 10(3) (1999), 626–634, Appendix A, Equations (32)–(34), [doi:10.1109/72.761722](https://doi.org/10.1109/72.761722).
- A. Hyvärinen and E. Oja, "A fast fixed-point algorithm for independent component analysis", *Neural Computation* 9(7) (1997), 1483–1492, Theorem 1, [doi:10.1162/neco.1997.9.7.1483](https://doi.org/10.1162/neco.1997.9.7.1483).
