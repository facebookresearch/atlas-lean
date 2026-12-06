# Polynomial approximation of 1/x and QSVT quantum linear system solver

On $D_\kappa = [-1, -1/\kappa] \cup [1/\kappa, 1]$ ($\kappa \ge 1$), an odd polynomial $P$ of degree $O(\kappa \log(\kappa/\varepsilon))$ satisfies $|P| \le 1$ on $[-1, 1]$ and $|P(x) - \frac{1}{2\kappa x}| \le \varepsilon$ on $D_\kappa$; QSVT then solves quantum linear systems with $O(\log(1/\varepsilon))$ precision scaling.

Let $\kappa \ge 1$ and $\varepsilon \in (0, 1/2)$, and let $D_\kappa = [-1, -1/\kappa] \cup [1/\kappa, 1]$.

**(1) Odd polynomial approximation to $1/x$ on $D_\kappa$.** (Childs–Kothari–Somma 2017, Lemmas 14 and 17; Gilyén–Su–Low–Wiebe 2019, arXiv:1806.01838v1, Corollary 69) There exists an odd real polynomial $P \in \mathbb{R}[x]$ of degree $d = O(\kappa \log(\kappa / \varepsilon))$ such that $|P(x)| \le 1$ for all $x \in [-1, 1]$ and

$$
\max_{x \in D_\kappa} \left|P(x) - \frac{1}{2 \kappa x}\right| \le \varepsilon.
$$

**(2) QSVT block-encoded matrix inversion.** (Gilyén–Su–Low–Wiebe 2019, arXiv:1806.01838v1, Theorem 41) Given an $(\alpha, a, 0)$-block-encoding $U$ of a matrix $A$ whose singular values lie in $[\alpha/\kappa, \alpha]$ (so $A/\alpha$ has singular values in $[1/\kappa, 1]$), applying odd QSVT with $P$ produces a $(2\kappa/\alpha, a + 1, 2\kappa\varepsilon/\alpha)$-block-encoding of $A^{-1}$ using $O(\kappa \log(\kappa / \varepsilon))$ queries to $U$ and $U^\dagger$. Preparing the normalized solution state $|A^{-1} b\rangle / \|A^{-1} b\|$ from $|b\rangle$ requires $O(\kappa^2 \log(\kappa / \varepsilon))$ queries using standard amplitude amplification, or $\tilde{O}(\kappa \log(1/\varepsilon))$ queries using variable-time amplitude amplification (Childs–Kothari–Somma 2017, Theorem 5).

## Proof sketch

Write $\frac{1}{x} = \frac{1 - (1 - x^2)^b}{x} + \frac{(1 - x^2)^b}{x} = x \sum_{j=0}^{b-1} (1 - x^2)^j + \frac{(1 - x^2)^b}{x}$ (Childs–Kothari–Somma 2017). Choosing $b = \Theta(\kappa^2 \log(\kappa/\varepsilon))$ makes the remainder $|(1-x^2)^b / x| \le \kappa (1 - \kappa^{-2})^b \le \varepsilon$ on $D_\kappa$, and expanding $(1 - x^2)^j$ in Chebyshev polynomials $T_{2k}(x)$ and truncating at degree $d = O(\sqrt{b \log(b/\varepsilon)}) = O(\kappa \log(\kappa/\varepsilon))$ preserves accuracy $\varepsilon$ via Chernoff tail bounds on binomial weights. Feeding the rescaled odd polynomial $\frac{1}{2\kappa} \cdot (\text{truncated sum})$ into QSVT yields the block-encoding of $A^{-1}$ in $O(d)$ queries.

## Depends on

- [Quantum singular value transformation (QSVT) theorem](quantum-singular-value-transformation-theorem.md)

## Proof depends on

- [Quantum singular value transformation (QSVT) theorem](quantum-singular-value-transformation-theorem.md)

## Sources

- A. M. Childs, R. Kothari and R. D. Somma, *Quantum algorithm for systems of linear equations with exponentially improved dependence on precision*, SIAM J. Comput. 46 (2017), 1920–1950, Lemmas 14 and 17 and Theorem 5. <https://doi.org/10.1137/16M1087072>
- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st Annual ACM STOC (2019), 193–204 (full version arXiv:1806.01838v1, Theorem 41 and Corollary 69). <https://doi.org/10.1145/3313276.3316366>
