# Gorman's aggregation theorem: exact aggregation and the polar form

Let $I \ge 2$ consumers have continuous, [locally nonsatiated](../local-nonsatiation-and-budget-exhaustion/locally-nonsatiated.md) utility functions $u_1, \dots, u_I : \mathbb{R}^n_{+} \to \mathbb{R}$, and for each $i$ let $x^i : \Omega \to \mathbb{R}^n_{+}$ be a continuously differentiable demand function rationalized by $u_i$, as in [Demand functions and the Slutsky matrix](demand-functions-and-slutsky-matrix.md). Let $v_i(p, m) = u_i\bigl(x^i(p, m)\bigr)$ be the indirect utility function of consumer $i$, and assume that each $v_i$ is differentiable on $\Omega$ with $\partial v_i / \partial m > 0$. Consider the following conditions.

1. (Exact aggregation.) There is a function $X : \Omega \to \mathbb{R}^n$ such that, for all $p \in \mathbb{R}^n_{++}$ and all $(m_1, \dots, m_I) \in \mathbb{R}^I_{++}$,

    $$\sum_{i=1}^{I} x^i(p, m_i) = X\Bigl(p, \sum_{i=1}^{I} m_i\Bigr).$$

2. (Parallel linear Engel curves.) There are functions $a^1, \dots, a^I$ and a common function $b$ from $\mathbb{R}^n_{++}$ to $\mathbb{R}^n$ such that $x^i(p, m) = a^i(p) + m\, b(p)$ for every $i$ and every $(p, m) \in \Omega$.
3. (Gorman form with a common wealth coefficient.) There are differentiable functions $a_1, \dots, a_I$ and a common differentiable function $b > 0$ on $\mathbb{R}^n_{++}$, and differentiable functions $F_1, \dots, F_I$ with $F_i' > 0$, each defined on an open interval containing the values $a_i(p) + b(p)\, m$ for $(p, m) \in \Omega$, such that for every $i$ and every $(p, m) \in \Omega$

    $$v_i(p, m) = F_i\bigl(a_i(p) + b(p)\, m\bigr).$$

Then conditions 1, 2 and 3 are equivalent.

## Remarks

Condition 3 says that consumer $i$'s preferences admit the indirect utility function $a_i(p) + b(p)\, m$, an increasing transformation of $v_i$. Writing $\alpha_i = -a_i / b$ and $\beta = 1 / b$, it reads $v_i(p, m) = F_i\bigl((m - \alpha_i(p)) / \beta(p)\bigr)$, and since $v_i$ is homogeneous of degree zero, $\alpha_i$ and $\beta$ are positively homogeneous of degree one: this is Gorman's polar form. Gorman (1953) related exact aggregation to parallel linear Engel curves, and Gorman (1961) derived the polar form. Mas-Colell, Whinston and Green state the result neglecting boundary constraints, so its content is local, and they call the condition very restrictive.

## Depends on

- [Demand functions and the Slutsky matrix](demand-functions-and-slutsky-matrix.md)
- [Local nonsatiation on a consumption set](../local-nonsatiation-and-budget-exhaustion/locally-nonsatiated.md)

## Proof depends on

- [Roy's identity](../duality-of-expenditure-and-indirect-utility/roy-s-identity.md)
- [Shephard's lemma for the expenditure function](../shephard-s-lemma/has-fderiv-at-expenditure-eq-hicksian-de.md)
- [Expenditure function](../expenditure-function/expenditure.md)
- [Expenditure at the indirect utility level equals wealth](../duality-of-expenditure-and-indirect-utility/expenditure-indirect-utility-eq.md)

## Expansion

A proof must establish the following implications. Write $e_i(p, w) = \min \lbrace p \cdot x : u_i(x) \ge w \rbrace$ for the expenditure function of consumer $i$.

- (1 implies 2.) Differentiating the aggregation identity in $m_i$ gives $\partial x^i / \partial m\, (p, m_i) = \partial X / \partial M\, (p, M)$ at the aggregate income $M = \sum_j m_j$. With $m_i$ fixed and the other incomes varying, $M$ takes every value above $m_i$, so $\partial X / \partial M\, (p, \cdot)$ is constant on $(m_i, \infty)$; as $m_i > 0$ is arbitrary, it is constant on $(0, \infty)$, equal to some $b(p)$, and $\partial x^i / \partial m = b(p)$ for every $i$ and every $m$. Integrating in $m$ gives the affine form with the common slope $b(p)$.
- (2 implies 1.) Summing gives $X(p, M) = \sum_i a^i(p) + M\, b(p)$.
- (3 implies 2.) Here $\partial v_i / \partial m = F_i'\, b > 0$, and Roy's identity gives

    $$x^i(p, m) = -\frac{\nabla a_i(p) + m\, \nabla b(p)}{b(p)},$$

    which is affine in $m$ with the common slope $-\nabla b / b$.

- (2 implies 3.) Fix $i$. Since $u_i$ is continuous and $v_i$ is strictly increasing in $m$, the set $W_i$ of utility levels $v_i(p, m)$, $m > 0$, is an open interval that does not depend on $p$, and local nonsatiation gives $e_i\bigl(p, v_i(p, m)\bigr) = m$. For $w \in W_i$, Shephard's lemma gives $\nabla_p e_i(p, w) = x^i\bigl(p, e_i(p, w)\bigr) = a^i(p) + e_i(p, w)\, b(p)$. For levels $w_0 \lt w_1$ in $W_i$, the function $d_i = e_i(\cdot, w_1) - e_i(\cdot, w_0)$ is positive and satisfies $\nabla d_i = d_i\, b$, so $b = \nabla \log d_i$. Since $b$ is common to all consumers and $\mathbb{R}^n_{++}$ is connected, the functions $d_i$ are positive multiples of one positive function $\beta$, positively homogeneous of degree one, with $b = \nabla \log \beta$, and the same argument gives $e_i(p, w) = \alpha_i(p) + c_i(w)\, \beta(p)$ for $w \in W_i$, with $\alpha_i = e_i(\cdot, w_0)$ and $c_i$ strictly increasing. Substituting $w = v_i(p, m)$ gives $v_i(p, m) = c_i^{-1}\bigl((m - \alpha_i(p)) / \beta(p)\bigr)$, which is condition 3 with $F_i = c_i^{-1}$, $a_i = -\alpha_i / \beta$ and common coefficient $1 / \beta$; $F_i$ is differentiable with $F_i' > 0$ because $\partial v_i / \partial m > 0$.

## Sources

- Andreu Mas-Colell, Michael D. Whinston and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, Section 4.B: the redistribution argument leading to condition (4.B.1) (pp. 106–107) and Proposition 4.B.1 (p. 107).
- W. M. Gorman, "Community Preference Fields", *Econometrica* 21(1):63–80, 1953, [doi:10.2307/1906943](https://doi.org/10.2307/1906943).
- W. M. Gorman, "On a Class of Preference Fields", *Metroeconomica* 13(2):53–56, 1961, [doi:10.1111/j.1467-999x.1961.tb00819.x](https://doi.org/10.1111/j.1467-999x.1961.tb00819.x).
