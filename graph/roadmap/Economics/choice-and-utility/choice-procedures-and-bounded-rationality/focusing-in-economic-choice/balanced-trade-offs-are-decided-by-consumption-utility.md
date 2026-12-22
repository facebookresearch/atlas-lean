# Balanced trade-offs are decided by consumption utility

Let $C$, $U$, $\Delta_k$, $g$ and $\tilde U$ be as in [focus-weighted utility](focus-weighted-utility.md), and assume $g > 0$. Options $c^1, c^2 \in C$ *generate a balanced trade-off* if for some integer $K_0 \ge 1$ and reals $p, m > 0$: exactly $K_0$ attributes $k$ have $u_k(c^1_k) - u_k(c^2_k) = p$, exactly $K_0$ attributes have $u_k(c^2_k) - u_k(c^1_k) = m$, and the remaining $K - 2K_0$ attributes have $u_k(c^1_k) = u_k(c^2_k)$. They *span the range of outcomes in all attributes* if

$$\min\{u_k(c^1_k), u_k(c^2_k)\} \le u_k(c_k) \le \max\{u_k(c^1_k), u_k(c^2_k)\}$$

for every $c \in C$ and every attribute $k$.

**Proposition.** Suppose $c^1, c^2 \in C$ generate a balanced trade-off and span the range of outcomes in all attributes, and that $c^1$ or $c^2$ maximizes $U$ over $C$. Then every option the agent is willing to choose from $C$ (every maximizer of $\tilde U(\cdot, C)$) maximizes $U$ over $C$.

## Depends on

- [Focus-weighted utility](focus-weighted-utility.md)

## Proof depends on

None beyond the statement prerequisites. Write $x_k$ for $u_k(x_k)$. The definitions are symmetric in $(c^1, p)$ and $(c^2, m)$, so assume $c^1$ maximizes $U$. Subtracting the constant $c^2_k$ from attribute $k$ changes neither the ranges nor any difference of $\tilde U$ or $U$, so take $c^2 = 0$. Let $A$ be the $K_0$ attributes with $c^1_i = p$ and $B$ the $K_0$ attributes with $c^1_i = -m$.

- Spanning gives $0 \le c_i \le p$ for $i \in A$, $-m \le c_i \le 0$ for $i \in B$ and $c_i = 0$ elsewhere, for every $c \in C$. So $\Delta_i(C) = p$ on $A$, $m$ on $B$, and $0$ elsewhere.
- $U(c^1) \ge U(c^2)$ gives $K_0 p \ge K_0 m$, so $p \ge m$ and $g(p) \ge g(m) > 0$.
- Take $c' \in C$ with $U(c') < U(c^1)$. Then $\sum_{i \in A} (p - c'_i) > \sum_{i \in B} (c'_i + m)$, both sums of nonnegative terms, so $\sum_{i \in A} (p - c'_i) > 0$, and

    $$\tilde U(c^1, C) - \tilde U(c', C) = g(p) \sum_{i \in A} (p - c'_i) - g(m) \sum_{i \in B} (c'_i + m) \ge g(m)\Big[\sum_{i \in A} (p - c'_i) - \sum_{i \in B} (c'_i + m)\Big] > 0.$$

- So no option with lower consumption utility than $c^1$ maximizes $\tilde U(\cdot, C)$.

The page assumes $g > 0$.

## Sources

- B. Kőszegi and A. Szeidl, "A model of focusing in economic choice", *Quarterly Journal of Economics* 128(1) (2013), 53–104, <https://doi.org/10.1093/qje/qjs049>, Section III.B: the definition of balanced trade-offs and Proposition 3 (rationality in balanced trade-offs), p. 66; proof in Appendix D, pp. 100–101. The source's "span the range of possible outcomes in all attributes" is read with the Section III.A definition of spanning, applied to every attribute; "the agent makes a consumption-utility-maximizing choice" is read as: every option she is willing to choose maximizes consumption utility, which is what the source's proof shows.
