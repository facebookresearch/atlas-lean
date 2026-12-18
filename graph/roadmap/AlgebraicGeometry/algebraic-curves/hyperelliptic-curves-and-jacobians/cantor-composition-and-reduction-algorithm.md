# Cantor's composition and reduction algorithm for hyperelliptic Jacobians

Given Mumford representations $(u_1, v_1)$ and $(u_2, v_2)$ of two reduced divisors on an imaginary hyperelliptic curve of genus $g \ge 2$, Cantor's algorithm computes the unique reduced divisor representing $[D_1] + [D_2] \in \mathrm{Jac}(C)(k)$ in $O(g^2)$ field operations.

Let $C/k: y^2 + h(x)y = f(x)$ be an imaginary hyperelliptic curve of genus $g \ge 2$, and let $(u_1, v_1)$ and $(u_2, v_2)$ be Mumford representations of two reduced divisors $D_1, D_2$ over $k$.

1. **Composition:** Compute $d_1 = \gcd(u_1, u_2) = e_1 u_1 + e_2 u_2$, then $d = \gcd(d_1, v_1 + v_2 + h) = c_1 d_1 + c_2(v_1 + v_2 + h)$ using the extended Euclidean algorithm in $k[x]$. Set

$$
u = \frac{u_1 u_2}{d^2}, \qquad v = \frac{c_1 e_1 u_1 v_2 + c_1 e_2 u_2 v_1 + c_2(v_1 v_2 + f)}{d} \bmod u.
$$

Then $(u, v)$ represents a semi-reduced divisor linearly equivalent to $D_1 + D_2$ with $\deg u \le 2g$.
2. **Reduction:** While $\deg u > g$, replace $(u, v)$ by

$$
u' = \operatorname{monic}\!\left(\frac{f - hv - v^2}{u}\right), \qquad v' = (-h - v) \bmod u'.
$$

Each reduction step strictly decreases $\deg u$ (in fact $\deg u' \le \deg u - 2$ whenever $\deg u > g + 1$, and $\deg u' \le g$ when $\deg u = g + 1$), preserves linear equivalence in $\mathrm{Pic}^0(C)(k)$, and terminates in at most $\lceil g/2 \rceil$ iterations with the unique Mumford representation of $[D_1] + [D_2]$.

## Depends on

- [Mumford representation of reduced divisors on hyperelliptic Jacobians](mumford-representation-of-reduced-divisors.md)
- [Group law on the rational points of the Jacobian](../jacobians-of-curves/inst-comm-group-eq.md)

## Proof depends on

- [Mumford representation of reduced divisors on hyperelliptic Jacobians](mumford-representation-of-reduced-divisors.md)
- [Group law on the rational points of the Jacobian](../jacobians-of-curves/inst-comm-group-eq.md)

## Expansion

Verify divisibility of $u_1 u_2$ by $d^2$ and of $c_1 e_1 u_1 v_2 + c_1 e_2 u_2 v_1 + c_2(v_1 v_2 + f)$ by $d$ from $u_i \mid (v_i^2 + h v_i - f)$; check that the reduction step corresponds to subtracting $\operatorname{div}(y - v(x))$ and applying the hyperelliptic involution; bound $\deg u' = \max(2g+1, 2\deg v) - \deg u \le \max(2g+1 - \deg u, \deg u - 2) < \deg u$.

## Sources

- D. G. Cantor, "Computing in the Jacobian of a hyperelliptic curve", *Mathematics of Computation* **48** (1987), 95–101, [doi:10.1090/S0025-5718-1987-0866101-0](https://doi.org/10.1090/S0025-5718-1987-0866101-0).
- N. Koblitz, "Hyperelliptic cryptosystems", *Journal of Cryptology* **1** (1989), 139–150, [doi:10.1007/BF02252872](https://doi.org/10.1007/BF02252872), Appendix (general characteristic extension).
