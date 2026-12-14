# Gorman's aggregation theorem: exact aggregation and the polar form

Let $I \ge 2$ consumers have continuous, [locally nonsatiated](../local-nonsatiation-and-budget-exhaustion/locally-nonsatiated.md) utility functions $u_1, \dots, u_I : \mathbb{R}^n_{+} \to \mathbb{R}$, and for each $i$ let $x^i : \Omega \to \mathbb{R}^n_{+}$ be a continuously differentiable demand function rationalized by $u_i$, as in [Demand functions and the Slutsky matrix](demand-functions-and-slutsky-matrix.md). Let $P \subseteq \mathbb{R}^n_{++}$ be a nonempty open convex set of prices and $J_1, \dots, J_I \subseteq (0, \infty)$ nonempty open income intervals such that for every $i$, every $p \in P$ and every $m_i \in J_i$, the bundle $x^i(p, m_i)$ lies in the interior $\mathbb{R}^n_{++}$, the indirect utility $v_i(p, m_i) = u_i\bigl(x^i(p, m_i)\bigr)$ is differentiable on $P \times J_i$ with $\partial v_i / \partial m > 0$, and for every $w \in \bigcup_{p \in P} v_i(p, J_i)$ the price slice $\lbrace p \in P : w \in v_i(p, J_i) \rbrace$ is connected. Write $J = \lbrace \sum_{i=1}^{I} m_i : m_i \in J_i \rbrace$. Consider the following conditions.

1. (Exact aggregation.) There is a function $X : P \times J \to \mathbb{R}^n$ such that, for all $p \in P$ and all $(m_1, \dots, m_I) \in \prod_{i=1}^{I} J_i$,

    $$\sum_{i=1}^{I} x^i(p, m_i) = X\Bigl(p, \sum_{i=1}^{I} m_i\Bigr).$$

2. (Parallel linear Engel curves.) There are functions $a^1, \dots, a^I$ and a common function $b$ from $P$ to $\mathbb{R}^n$ such that $x^i(p, m) = a^i(p) + m\, b(p)$ for every $i$ and every $(p, m) \in P \times J_i$.
3. (Gorman polar form with a common wealth coefficient.) There are differentiable functions $c_1, \dots, c_I$ and a common differentiable function $d > 0$ on $P$, and differentiable functions $F_1, \dots, F_I$ with $F_i' > 0$, each defined on an open interval containing the values $c_i(p) + d(p)\, m$ for $(p, m) \in P \times J_i$, such that for every $i$ and every $(p, m) \in P \times J_i$,

    $$v_i(p, m) = F_i\bigl(c_i(p) + d(p)\, m\bigr).$$

Then conditions 1, 2 and 3 are equivalent, with $b(p) = -\nabla \log d(p)$ on $P$.

## Remarks

Writing $\alpha_i(p) = -c_i(p) / d(p)$ and $\beta(p) = 1 / d(p)$, condition 3 reads $v_i(p, m) = F_i\bigl((m - \alpha_i(p)) / \beta(p)\bigr)$, which is Gorman's polar form; when $P$ is a cone, homogeneity of degree zero of $v_i$ makes $\alpha_i$ and $\beta$ positively homogeneous of degree one. Restricting to an open interior domain $P \times \prod_i J_i$ avoids the boundary collapse on $\mathbb{R}^n_{+}$: if condition 2 held for all $m > 0$ with $x^i(p, m) \in \mathbb{R}^n_{+}$, then $0 \le x^i_j(p, m) \le m / p_j \to 0$ as $m \to 0^{+}$ would force $a^i(p) = 0$ and identical homothetic demands $x^i(p, m) = m\, b(p)$.

## Depends on

- [Demand functions and the Slutsky matrix](demand-functions-and-slutsky-matrix.md)
- [Local nonsatiation on a consumption set](../local-nonsatiation-and-budget-exhaustion/locally-nonsatiated.md)

## Proof depends on

- [Roy's identity](../duality-of-expenditure-and-indirect-utility/roy-s-identity.md)
- [Shephard's lemma in infimum form](../shephard-s-lemma/has-fderiv-at-expenditure-eq-hicksian-de.md)
- [Expenditure function](../expenditure-function/expenditure.md)
- [Expenditure is concave on strictly positive prices](../expenditure-function/concave-on-expenditure-pos.md)
- [Expenditure at the indirect utility level equals wealth](../duality-of-expenditure-and-indirect-utility/expenditure-indirect-utility-eq.md)

## Expansion

A proof must establish the following implications. Write $e_i(p, w) = \min \lbrace p \cdot x : u_i(x) \ge w \rbrace$ for the expenditure function of consumer $i$.

- (1 implies 2.) Differentiating the aggregation identity in $m_i$ on $P \times \prod_j J_j$ gives $\partial x^i / \partial m\, (p, m_i) = \partial X / \partial M\, (p, M)$ at $M = \sum_j m_j$. Holding $p$ and $m_i$ fixed while varying the other incomes over their open intervals shows that $\partial X / \partial M\, (p, \cdot)$ is locally constant on the connected open interval $J$, hence equals a single vector $b(p)$ on $J$; thus $\partial x^i / \partial m\, (p, m) = b(p)$ for every $i$ and every $(p, m) \in P \times J_i$. Integrating in $m$ along $J_i$ yields $x^i(p, m) = a^i(p) + m\, b(p)$.
- (2 implies 1.) Summing over $i$ gives $X(p, M) = \sum_{i=1}^{I} a^i(p) + M\, b(p)$ on $P \times J$.
- (3 implies 2.) Here $\partial v_i / \partial m = F_i'\, d > 0$, and Roy's identity on $P \times J_i$ gives

    $$x^i(p, m) = -\frac{\nabla c_i(p) + m\, \nabla d(p)}{d(p)},$$

    which is affine in $m$ with the common slope $b(p) = -\nabla d(p) / d(p) = -\nabla \log d(p)$.

- (2 implies 3.) For each consumer $i$, since $u_i$ is continuous and $v_i(p, \cdot)$ is strictly increasing on $J_i$ for every $p \in P$, local nonsatiation gives $e_i\bigl(p, v_i(p, m)\bigr) = m$ on $P \times J_i$. On the open set $W_i = \lbrace (p, w) : p \in P,\ w \in v_i(p, J_i) \rbrace$, the identity $v_i\bigl(p, e_i(p, w)\bigr) = w$ together with differentiability of $v_i$ and $\partial v_i / \partial m > 0$ implies by implicit differentiation that $e_i(\cdot, w)$ is differentiable on $W_i$ (with $\nabla_p e_i = -\nabla_p v_i / (\partial v_i / \partial m)$); Shephard's lemma in infimum form then gives $\nabla_p e_i(p, w) = x^i\bigl(p, e_i(p, w)\bigr) = a^i(p) + e_i(p, w)\, b(p)$. Given any $p^0 \in P$, choose two utility levels $w' \lt w''$ in the open interval $v_i(p^0, J_i)$ and an open neighborhood $U \subseteq P$ of $p^0$ such that $(p, w'), (p, w'') \in W_i$ for every $p \in U$; then the positive difference $\delta_i(p) = e_i(p, w'') - e_i(p, w')$ satisfies $\nabla \delta_i = \delta_i\, b$, so $b = \nabla \log \delta_i$ on $U$. Since $b = \partial x^i / \partial m$ is continuous and, by the above, locally exact on the open convex set $P$, it is globally exact on $P$: solving $\nabla \log \beta = b$ gives a positive differentiable function $\beta$ on $P$, unique up to a positive constant factor. Since $b$ is common to all consumers, the same $\beta$ (and hence $d = 1 / \beta$) serves every $i$. Likewise, for each $i$ and each $(p^0, w^0) \in W_i$, $\nabla_p(e_i(\cdot, w^0) / \beta) = a^i / \beta$ on an open neighborhood of $p^0$, so $a^i / \beta$ (continuous because $a^i = x^i - m\, b$) is locally exact on the convex set $P$ and integrates to a differentiable potential $\tilde{\alpha}_i$ on $P$ with $\nabla \tilde{\alpha}_i = a^i / \beta$. Then $\nabla_p\bigl(e_i(p, w) / \beta(p) - \tilde{\alpha}_i(p)\bigr) = 0$ on $W_i$; because every slice $\lbrace p \in P : w \in v_i(p, J_i) \rbrace$ is connected, $e_i(p, w) / \beta(p) - \tilde{\alpha}_i(p)$ depends only on $w$, giving $e_i(p, w) = \alpha_i(p) + \gamma_i(w)\, \beta(p)$ on $W_i$ with $\alpha_i = \beta\, \tilde{\alpha}_i$ and $\gamma_i$ strictly increasing. Substituting $w = v_i(p, m)$ gives $v_i(p, m) = \gamma_i^{-1}\bigl((m - \alpha_i(p)) / \beta(p)\bigr)$, which is condition 3 with $F_i = \gamma_i^{-1}$, $c_i = -\alpha_i / \beta$ and $d = 1 / \beta$, so $b = \nabla \log \beta = -\nabla \log d$; $F_i$ is differentiable with $F_i' > 0$ because $\partial v_i / \partial m > 0$.

## Sources

- Andreu Mas-Colell, Michael D. Whinston and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, Section 4.B: the redistribution argument leading to condition (4.B.1) (pp. 106–107) and Proposition 4.B.1 (p. 107), stated away from boundary constraints.
- W. M. Gorman, "Community Preference Fields", *Econometrica* 21(1):63–80, 1953, [doi:10.2307/1906943](https://doi.org/10.2307/1906943).
- W. M. Gorman, "On a Class of Preference Fields", *Metroeconomica* 13(2):53–56, 1961, [doi:10.1111/j.1467-999x.1961.tb00819.x](https://doi.org/10.1111/j.1467-999x.1961.tb00819.x).
