# Mumford representation of reduced divisors on hyperelliptic Jacobians

Every element of the Jacobian $\mathrm{Jac}(C)(k)$ of an imaginary hyperelliptic curve $C: y^2 + h(x)y = f(x)$ of genus $g \ge 2$ is uniquely represented by a pair of polynomials $(u(x), v(x)) \in k[x]^2$ with $u$ monic, $\deg v < \deg u \le g$, and $u \mid (v^2 + hv - f)$.

Let $C/k$ be a hyperelliptic curve of genus $g \ge 2$ given by an imaginary Weierstrass model $y^2 + h(x)y = f(x)$ with unique point at infinity $\infty$. A degree-zero divisor $D = \sum_{i=1}^r P_i - r\infty$ ($P_i \in C(\bar{k}) \setminus \{\infty\}$) is **semi-reduced** if no pair $P_i, P_j$ satisfies $P_i = \iota(P_j)$ unless $P_i = P_j$ is a ramification point occurring with multiplicity at most $1$; it is **reduced** if in addition $r \le g$.

By Riemann–Roch, every divisor class $[D] \in \mathrm{Pic}^0(C)(k) \cong \mathrm{Jac}(C)(k)$ contains a unique $k$-rational reduced divisor. Its **Mumford representation** is the unique pair $(u(x), v(x)) \in k[x] \times k[x]$ satisfying:

1. $u(x)$ is monic of degree $r \le g$ (with $u(x) = 1, v(x) = 0$ representing the identity $0 \in \mathrm{Jac}(C)$);
2. $\deg v < \deg u$ (using $\deg 0 = -\infty$);
3. $u(x)$ divides $v(x)^2 + h(x)v(x) - f(x)$ in $k[x]$.

Conversely, any pair $(u, v) \in k[x]^2$ satisfying (1)–(3) defines the unique reduced divisor $D = \operatorname{div}(u, y - v) = \sum_{\alpha} m_\alpha (\alpha, v(\alpha)) - (\deg u)\infty$, where $\alpha$ runs over the roots of $u$ with multiplicities $m_\alpha$.

## Depends on

- [Hyperelliptic curve and affine Weierstrass model](hyperelliptic-curve-and-weierstrass-model.md)
- [Jacobian of a smooth proper curve](../jacobians-of-curves/jacobian.md)

## Proof depends on

None.

## Sources

- D. Mumford, *Tata Lectures on Theta II*, Progress in Mathematics 43, Birkhäuser, 1984, [doi:10.1007/978-0-8176-4578-6](https://doi.org/10.1007/978-0-8176-4578-6), Chapter IIIa, Section 1 (Proposition 1.2).
- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, [doi:10.1017/CBO9781139012843](https://doi.org/10.1017/CBO9781139012843), Theorem 10.3.5.
