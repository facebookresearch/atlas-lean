# Pettie's sharp bounds on Davenport–Schinzel sequences of every order

Pettie determined the length of Davenport–Schinzel sequences of every fixed order up to a 1+o(1) factor in the exponent, settling the odd orders, which behave essentially like the preceding even orders.

**Theorem (Pettie, 2015).** An *$(n, s)$ Davenport–Schinzel sequence* is a finite sequence over an alphabet of $n$ symbols with no two equal adjacent elements and no alternating subsequence $a \cdots b \cdots a \cdots b \cdots$ of length $s + 2$ for distinct symbols $a, b$; $\lambda_s(n)$ is the maximum length of such a sequence, and $\alpha(n)$ is the inverse Ackermann function. Here $\alpha$ is normalized as in the source: $a_{1,j} = 2^j$ for $j \ge 1$, $a_{i,1} = 2$ for $i \ge 2$, and $a_{i,j} = w \cdot a_{i-1,w}$ with $w = a_{i,j-1}$ for $i, j \ge 2$; then $\alpha(n, m) = \min\{i : a_{i,j} \ge m\}$ with $j = \max\{\lceil n/m \rceil, 3\}$, and $\alpha(n) = \alpha(n, n)$. For every fixed $s \ge 1$, as $n \to \infty$,

$$
\lambda_s(n) = \begin{cases} n & s = 1,\\ 2n - 1 & s = 2,\\ 2n\alpha(n) + O(n) & s = 3,\\ \Theta\bigl(n\, 2^{\alpha(n)}\bigr) & s = 4,\\ \Theta\bigl(n\, \alpha(n)\, 2^{\alpha(n)}\bigr) & s = 5,\\ n \cdot 2^{(1 + o(1))\, \alpha(n)^t / t!} & s \ge 6 \text{ even or odd}, \ t = \lfloor (s - 2)/2 \rfloor. \end{cases}
$$

The last row means: for every $\varepsilon > 0$ there is $n_0$ such that $n\, 2^{(1 - \varepsilon)\alpha(n)^t/t!} \le \lambda_s(n) \le n\, 2^{(1 + \varepsilon)\alpha(n)^t/t!}$ for all $n \ge n_0$. The even orders $s \ge 4$ restate the Agarwal–Sharir–Shor and Nivasch bounds. The new case is the odd orders $s \ge 5$: before this work only $\lambda_{s-1}(n) < \lambda_s(n) < n\, \alpha(n)^{(1 + o(1))\alpha(n)^t/t!}$ was known for them. Pettie notes that published definitions of $\alpha$ differ by bounded amounts, and that a bound expressed through a generic $\alpha$ cannot pin down the exponent more precisely than $(1 + o(1))\alpha(n)^t/t!$.

## Expansion

The upper bounds refine Nivasch's recursive decomposition of a sequence into blocks and its recurrence for $\lambda_s(n, m)$, the maximum length with $m$ blocks. Pettie's derivation trees record how a sequence arises from global and local subsequences. A finer analysis of how middle symbols of a block may interleave in odd orders shows that the extra $\log \alpha(n)$ factor in Nivasch's odd-order exponent is unnecessary: odd orders are dominated by the nesting structure of the preceding even order. The new lower bound for $s = 5$, $\Omega(n\, \alpha(n)\, 2^{\alpha(n)})$, comes from an explicit recursive construction. For odd $s \ge 7$ the lower bounds follow from $\lambda_s \ge \lambda_{s-1}$ and the even-order lower bounds.

Key unstated prerequisites needed before this node is ready for formalization:

- Nivasch's upper bounds, block decomposition and recurrences for $\lambda_s(n, m)$
- Pettie's derivation trees and the analysis of nested versus interleaved symbols in odd orders
- Agarwal–Sharir–Shor-type lower-bound constructions and monotonicity $\lambda_{s-1} \le \lambda_s$
- Ackermann's function in the source's normalization and its inverse

## Depends on

- [Davenport–Schinzel sequence](davenport-schinzel-sequence.md)
- [Order-three Davenport–Schinzel sequences have length $\Theta(n\,\alpha(n))$](order-three-davenport-schinzel-sequences-have-length-theta-n-alpha-n.md)
- [Inverse Ackermann function](inverse-ackermann-function.md)

## Proof depends on

- [Davenport–Schinzel sequence](davenport-schinzel-sequence.md)
- [Order-three Davenport–Schinzel sequences have length $\Theta(n\,\alpha(n))$](order-three-davenport-schinzel-sequences-have-length-theta-n-alpha-n.md)
- [Inverse Ackermann function](inverse-ackermann-function.md)
- [Nivasch's improved bounds for Davenport–Schinzel sequences](nivasch-improved-davenport-schinzel-bounds.md)

## Sources

- S. Pettie, "Sharp bounds on Davenport–Schinzel sequences of every order", *Journal of the ACM* 62(5) (2015), 1–40, [https://doi.org/10.1145/2794075](https://doi.org/10.1145/2794075) (main theorem of Section 1 (New Results), together with the remark on Ackermann invariance).
