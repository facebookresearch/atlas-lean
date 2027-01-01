# Gorman's aggregation theorem: exact aggregation and the polar form

Let $I \ge 2$ consumers have continuously differentiable demand functions $x^1, \dots, x^I : \Omega \to \mathbb{R}^n_{+}$ as in [Demand functions and the Slutsky matrix](demand-functions-and-slutsky-matrix.md). Let $P \subseteq \mathbb{R}^n_{++}$ be a nonempty open set of prices and $J_1, \dots, J_I \subseteq (0, \infty)$ nonempty open income intervals, and write $J = \lbrace \sum_{i=1}^{I} m_i : m_i \in J_i \rbrace$. Consider the following conditions on $P \times \prod_{i=1}^{I} J_i$:

1. (Exact aggregation.) There is a function $X : P \times J \to \mathbb{R}^n$ such that, for all $p \in P$ and all $(m_1, \dots, m_I) \in \prod_{i=1}^{I} J_i$,

    $$\sum_{i=1}^{I} x^i(p, m_i) = X\Bigl(p, \sum_{i=1}^{I} m_i\Bigr).$$

2. (Parallel linear Engel curves.) There are functions $a^1, \dots, a^I$ and a common function $b$ from $P$ to $\mathbb{R}^n$ such that $x^i(p, m) = a^i(p) + m\, b(p)$ for every $i$ and every $(p, m) \in P \times J_i$.

Then:

- **Equivalence of exact aggregation and parallel linear Engel curves.** Conditions 1 and 2 are equivalent.
- **Sufficiency of the Gorman polar form.** Suppose each consumer $i$ has a continuous, [locally nonsatiated](../local-nonsatiation-and-budget-exhaustion/locally-nonsatiated.md) utility function $u_i$ rationalizing $x^i$, with indirect utility $v_i(p, m) = u_i\bigl(x^i(p, m)\bigr)$ on $P \times J_i$ of the Gorman polar form with a common wealth coefficient: there are differentiable functions $c_1, \dots, c_I$ and a common differentiable function $d > 0$ on $P$, and differentiable functions $F_1, \dots, F_I$ with $F_i' > 0$ defined on open intervals containing the values $c_i(p) + d(p)\, m$, such that

    $$v_i(p, m) = F_i\bigl(c_i(p) + d(p)\, m\bigr), \qquad (p, m) \in P \times J_i.$$

    Then condition 2 (and hence condition 1) holds on $P \times \prod_{i=1}^{I} J_i$, with common slope $b(p) = -\nabla \log d(p)$.

## Remarks

Mas-Colell, Whinston and Green (Section 4.B, pp. 106–107) establish the equivalence between exact aggregation and parallel linear Engel curves via the wealth-redistribution condition (4.B.1), and state the Gorman polar form characterization in Proposition 4.B.1 (p. 107), deriving sufficiency from Roy's identity (Exercise 4.B.1) while noting that, away from boundary constraints, the local validity of the polar-form necessity converse (2 implies Gorman polar form) is due to Gorman (1953, 1961). Writing $\alpha_i(p) = -c_i(p) / d(p)$ and $\beta(p) = 1 / d(p)$ puts the polar form into $v_i(p, m) = F_i\bigl((m - \alpha_i(p)) / \beta(p)\bigr)$. Restricting to an open domain $P \times \prod_i J_i$ avoids boundary collapse on $\mathbb{R}^n_{+}$: if condition 2 held for all $m > 0$ with $x^i(p, m) \in \mathbb{R}^n_{+}$ and $p \cdot x^i(p, m) \le m$ for every $m > 0$, then $0 \le x^i_j(p, m) \le m / p_j \to 0$ as $m \to 0^{+}$ would force $a^i(p) = 0$ and identical homothetic demands $x^i(p, m) = m\, b(p)$.

## Depends on

- [Demand functions and the Slutsky matrix](demand-functions-and-slutsky-matrix.md)
- [Local nonsatiation on a consumption set](../local-nonsatiation-and-budget-exhaustion/locally-nonsatiated.md)

## Proof depends on

- [Roy's identity](../duality-of-expenditure-and-indirect-utility/roy-s-identity.md)

## Expansion

A proof must establish the following implications.

- (1 implies 2.) Differentiating the aggregation identity in $m_i$ on $P \times \prod_j J_j$ gives $\partial x^i / \partial m\, (p, m_i) = \partial X / \partial M\, (p, M)$ at $M = \sum_j m_j$. Holding $p$ and $m_i$ fixed while varying the other incomes over their open intervals shows that $\partial X / \partial M\, (p, \cdot)$ is locally constant on the connected open interval $J$, hence equals a single vector $b(p)$ on $J$; thus $\partial x^i / \partial m\, (p, m) = b(p)$ for every $i$ and every $(p, m) \in P \times J_i$. Integrating in $m$ along $J_i$ yields $x^i(p, m) = a^i(p) + m\, b(p)$.
- (2 implies 1.) Summing over $i$ gives $X(p, M) = \sum_{i=1}^{I} a^i(p) + M\, b(p)$ on $P \times J$.
- (Gorman polar form implies 2.) Here $\partial v_i / \partial m = F_i'\, d > 0$ on $P \times J_i$, and [Roy's identity](../duality-of-expenditure-and-indirect-utility/roy-s-identity.md) gives

    $$x^i(p, m) = -\frac{\nabla_p v_i(p, m)}{\partial v_i / \partial m\,(p, m)} = -\frac{\nabla c_i(p) + m\, \nabla d(p)}{d(p)},$$

    which is affine in $m$ with the common slope $b(p) = -\nabla d(p) / d(p) = -\nabla \log d(p)$.

## Sources

- Andreu Mas-Colell, Michael D. Whinston and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, Section 4.B: the wealth-redistribution argument leading to condition (4.B.1) (pp. 106–107, equivalence of conditions 1 and 2) and Proposition 4.B.1 with Exercise 4.B.1 (p. 107, sufficiency of the Gorman polar form via Roy's identity, noting local validity away from boundary constraints).
- W. M. Gorman, "Community Preference Fields", *Econometrica* 21(1):63–80, 1953, [doi:10.2307/1906943](https://doi.org/10.2307/1906943) (historical origin of the parallel-Engel-curve aggregation characterization).
- W. M. Gorman, "On a Class of Preference Fields", *Metroeconomica* 13(2):53–56, 1961, [doi:10.1111/j.1467-999x.1961.tb00819.x](https://doi.org/10.1111/j.1467-999x.1961.tb00819.x) (historical origin of the Gorman polar form characterization).
