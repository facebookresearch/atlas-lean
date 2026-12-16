# Creative telescoping certificate for Apéry's recurrence

The Apéry numbers $A_n = \sum_{k=0}^n \binom{n}{k}^2 \binom{n+k}{k}^2$ satisfy $(n+2)^3 A_{n+2} - (2n+3)(17n^2 + 51n + 39) A_{n+1} + (n+1)^3 A_n = 0$ for all $n \ge 0$, certified directly by an explicit creative telescoping pair $(L, G)$.

For every integer $n \ge 0$ and every integer $k \in \mathbb{Z}$ (with $\binom{a}{b} = 0$ outside $0 \le b \le a$), let $F(n, k) = \binom{n}{k}^2 \binom{n + k}{k}^2$ be the summand of the [Apéry number](../../../NumberTheory/zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/sequences/apery-number.md) $A_n = \sum_{k=0}^{n} F(n, k)$. Define the second-order recurrence operator

$$
L(n, S_n) = (n + 2)^3 S_n^2 - (2n + 3)(17 n^2 + 51 n + 39) S_n + (n + 1)^3,
$$

the rational certificate

$$
R(n, k) = \frac{4(2n + 3)\, k^4\, \bigl(2 k^2 - 3k - 4(n + 1)(n + 2)\bigr)}{(n + 1 - k)^2 (n + 2 - k)^2} \in \mathbb{Q}(n, k),
$$

and the removable-singularity mate defined for all $n \ge 0$ and all $k \in \mathbb{Z}$ by

$$
G(n, k) = \frac{4(2n + 3)\bigl(2 k^2 - 3k - 4(n + 1)(n + 2)\bigr)}{(n + 1)^2}\, \binom{n + 1}{k - 1}^2 (n + k)^2 \binom{n + k - 1}{k - 1}^2.
$$

Then:

1. **Certificate identity and compact support:** For every $n \ge 0$ and $1 \le k \le n$, $G(n, k) = R(n, k)\, F(n, k)$; for all $k \le 0$ and all $k \ge n + 3$, $G(n, k) = 0$ (so $\operatorname{supp}_k G(n, \cdot) \subseteq \{1, \dots, n + 2\}$).
2. **Exact creative telescoping equation:** For every integer $n \ge 0$ and every integer $k \in \mathbb{Z}$,

$$
(n + 2)^3 F(n + 2, k) - (2n + 3)(17 n^2 + 51 n + 39) F(n + 1, k) + (n + 1)^3 F(n, k) = G(n, k + 1) - G(n, k).
$$

3. **Telescoped recurrence:** Summing over $k \in \mathbb{Z}$ yields $G(n, n + 3) - G(n, 0) = 0$, certifying

$$
(n + 2)^3 A_{n + 2} - (2n + 3)(17 n^2 + 51 n + 39) A_{n + 1} + (n + 1)^3 A_n = 0
$$

for all $n \ge 0$, with initial values $A_0 = 1$ and $A_1 = 5$.

## Depends on

- [Creative telescoping pair (Z-pair)](../wilf-zeilberger-creative-telescoping/creative-telescoping-pair.md)
- [Inhomogeneous recurrences from finite-range creative telescoping](../wilf-zeilberger-creative-telescoping/inhomogeneous-creative-telescoping-boundaries.md)
- [Apéry number](../../../NumberTheory/zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/sequences/apery-number.md)

## Proof depends on

- [Creative telescoping pair (Z-pair)](../wilf-zeilberger-creative-telescoping/creative-telescoping-pair.md)
- [Inhomogeneous recurrences from finite-range creative telescoping](../wilf-zeilberger-creative-telescoping/inhomogeneous-creative-telescoping-boundaries.md)
- [Apéry number](../../../NumberTheory/zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/sequences/apery-number.md)

## Sources

- D. Zeilberger, "A holonomic systems approach to special functions identities," *J. Comput. Appl. Math.* 32 (1990), 321–368, <https://doi.org/10.1016/0377-0427(90)90042-X>.
- D. Zeilberger, "The method of creative telescoping," *J. Symbolic Comput.* 11 (1991), 195–204 (§4), <https://doi.org/10.1016/S0747-7171(08)80044-2>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 6 (§6.4, Apéry's recurrence), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
- A. van der Poorten, "A proof that Euler missed ... Apéry's proof of the irrationality of $\zeta(3)$," *Math. Intelligencer* 1 (1979), 195–203 (§4), <https://doi.org/10.1007/BF03028234>.
