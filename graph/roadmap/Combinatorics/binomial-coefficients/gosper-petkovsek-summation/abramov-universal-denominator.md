# Abramov's universal denominator theorem for rational recurrence solutions

Every rational solution of a linear difference equation $\sum_{i=0}^d p_i(n) y(n+i) = f(n)$ over $K[n]$ has denominator dividing an explicitly computable universal denominator determined by the dispersion of $p_d(n - d)$ and $p_0(n)$.

Let $K$ be a field of characteristic $0$, let $L = \sum_{i=0}^{d} p_i(n)\, S_n^i$ be a linear difference operator with $p_0, \dots, p_d \in K[n]$ and $p_0 \neq 0$, $p_d \neq 0$, and let $f \in K[n]$. Define $A(n) = p_d(n - d)$, $B(n) = p_0(n)$, and $M = \operatorname{disp}(A, B)$.

Initialize $U(n) = 1$, $a(n) = A(n)$, and $b(n) = B(n)$. If $M \ge 0$, iterate for $j = M, M - 1, \dots, 0$ in descending order:

$$
g_j(n) = \gcd\bigl(a(n),\, b(n + j)\bigr), \qquad a(n) \leftarrow \frac{a(n)}{g_j(n)}, \qquad b(n) \leftarrow \frac{b(n)}{g_j(n - j)}, \qquad U(n) \leftarrow U(n) \prod_{s=0}^{j} g_j(n - s).
$$

Then for every rational function $y = u/v \in K(n)$ (with $u, v \in K[n]$, $\gcd(u, v) = 1$) satisfying $L(y) = f$, the denominator $v(n)$ divides $U(n)$. Substituting $y(n) = w(n) / U(n)$ reduces finding all rational solutions of $L(y) = f$ to finding polynomial solutions $w \in K[n]$ of an induced linear difference equation.

## Depends on

- [Dispersion of two polynomials](polynomial-dispersion.md)
- [Linear difference operator with polynomial coefficients](linear-difference-operator.md)

## Proof depends on

- [Dispersion of two polynomials](polynomial-dispersion.md)
- [Linear difference operator with polynomial coefficients](linear-difference-operator.md)

## Sources

- S. A. Abramov, "Rational solutions of linear differential and difference equations with polynomial coefficients," *USSR Comput. Math. Math. Phys.* 29 (1989), no. 6, 7–12, <https://doi.org/10.1016/S0041-5553(89)80002-3>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 7 (§7.4), <https://doi.org/10.1007/978-3-7091-0445-3>.
