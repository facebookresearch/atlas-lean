# Gorman's Polar Form Exact Linear Aggregation Theorem

Gorman (1953) showed that aggregate demand depends on the income distribution only through aggregate income exactly when all consumers have parallel linear Engel curves, and Gorman (1961) identified the preferences with linear Engel curves as those whose indirect utility has the polar form below.

## Statement

Let $I \ge 2$ consumers have continuous, locally nonsatiated utility functions $u_1, \dots, u_I : \mathbb{R}^n_{+} \to \mathbb{R}$, and suppose that for every $i$ and every $(p, m) \in \Omega$ the bundle $x^i(p, m)$ is the unique maximizer of $u_i$ over $B(p, m)$, so that $x^1, \dots, x^I : \Omega \to \mathbb{R}^n_{+}$ are demand functions (see [Demand Functions and the Slutsky Matrix](demand-functions-and-slutsky-matrix.md)), assumed continuously differentiable. Let $v_i(p, m) = u_i\bigl(x^i(p, m)\bigr)$ be the indirect utility function and $e_i(p, w) = \min \lbrace p \cdot x : u_i(x) \ge w \rbrace$ the expenditure function of consumer $i$. Let $J_1, \dots, J_I \subseteq \mathbb{R}_{++}$ be nonempty open intervals of incomes, and assume that each $v_i$ is differentiable on $\mathbb{R}^n_{++} \times J_i$ with $\partial v_i / \partial m > 0$ there. Let $R_i$ be the set of $(p, m) \in \mathbb{R}^n_{++} \times J_i$ such that $e_i\bigl(p', v_i(p, m)\bigr) \in J_i$ for every $p' \in \mathbb{R}^n_{++}$: the price–wealth region on which the expenditure function at the utility level $v_i(p, m)$ stays in $J_i$. Consider the following conditions.

1. (Exact aggregation.) There is a function $X$ such that, for all $p \in \mathbb{R}^n_{++}$ and all $(m_1, \dots, m_I) \in J_1 \times \dots \times J_I$,

    $$\sum_{i=1}^{I} x^i(p, m_i) = X\Bigl(p, \sum_{i=1}^{I} m_i\Bigr).$$

2. (Parallel linear Engel curves.) There are functions $a^1, \dots, a^I$ and a common function $b$ from $\mathbb{R}^n_{++}$ to $\mathbb{R}^n$ such that $x^i(p, m) = a^i(p) + m\, b(p)$ for every $i$, every $p \in \mathbb{R}^n_{++}$ and every $m \in J_i$.
3. (Gorman polar form.) There are differentiable functions $\alpha_1, \dots, \alpha_I$ and a common differentiable function $\beta > 0$, all positively homogeneous of degree one on $\mathbb{R}^n_{++}$, and strictly increasing differentiable functions $F_1, \dots, F_I$ with $F_i' > 0$ such that, for every $i$ and every $(p, m) \in R_i$,

    $$v_i(p, m) = F_i\!\left(\frac{m - \alpha_i(p)}{\beta(p)}\right).$$

Then conditions 1 and 2 are equivalent, and they imply condition 3. Conversely, if condition 3 holds for every $i$ with $R_i$ replaced by $\mathbb{R}^n_{++} \times J_i$, then condition 2 holds.

## Depends on

- [Demand Functions and the Slutsky Matrix](demand-functions-and-slutsky-matrix.md)
- [Indirect utility](../duality-of-expenditure-and-indirect-utility/indirect-utility-eq-of-is-marshallian-de.md)

## Proof depends on

- [Roy's identity](../duality-of-expenditure-and-indirect-utility/roy-s-identity.md)
- [Shephard's lemma for the expenditure function](../shephard-s-lemma/has-fderiv-at-expenditure-eq-hicksian-de.md)
- [Expenditure function](../expenditure-function/expenditure.md)

## Expansion

A proof must establish the following implications.

- (1 implies 2.) Differentiating the aggregation identity in $m_i$ shows that $\partial x^i / \partial m (p, m_i)$ equals $\partial X / \partial M$ at the aggregate income for every $i$. Since each $m_i$ varies over $J_i$ independently of the others, this derivative depends neither on $i$ nor on $m_i$; integrating over $J_i$ gives the affine form with a common slope $b(p)$.
- (2 implies 1.) Summing gives $X(p, M) = \sum_i a^i(p) + M\, b(p)$.
- (3 implies 2.) If the polar form holds on $\mathbb{R}^n_{++} \times J_i$, then $\partial v_i / \partial m = F_i' / \beta > 0$ there, and Roy's identity gives

    $$x^i(p, m) = \nabla \alpha_i(p) + \frac{m - \alpha_i(p)}{\beta(p)}\, \nabla \beta(p),$$

    which is affine in $m$ with the common slope $\nabla \beta / \beta = \nabla \log \beta$.

- (2 implies 3.) Fix $i$ and call a utility level $w$ admissible if $e_i(p, w) \in J_i$ for every $p$; since $e_i\bigl(p, v_i(p, m)\bigr) = m$ by local nonsatiation, the points of $R_i$ are the pairs $\bigl(p, e_i(p, w)\bigr)$ with $w$ admissible. For admissible $w$, Shephard's lemma gives $\nabla_p e_i(p, w) = x^i\bigl(p, e_i(p, w)\bigr) = a^i(p) + e_i(p, w)\, b(p)$. Differencing two admissible levels $w_0 \lt w_1$, the function $d_i = e_i(\cdot, w_1) - e_i(\cdot, w_0)$ is positive and satisfies $\nabla d_i = d_i\, b$, that is, $b = \nabla \log d_i$. Since $b$ is common to all consumers, the functions $d_i$ are positive multiples of one function $\beta$, positively homogeneous of degree one, with $b = \nabla \log \beta$. Hence $e_i(p, w) = \alpha_i(p) + c_i(w)\, \beta(p)$ for admissible $w$, with $\alpha_i = e_i(\cdot, w_0)$ and $c_i$ strictly increasing; inverting in $w$ gives the polar form on $R_i$ with $F_i = c_i^{-1}$, which is differentiable with $F_i' > 0$ because $\partial v_i / \partial m > 0$. A consumer with at most one admissible level satisfies condition 3 with $\alpha_i = e_i(\cdot, w_0)$ for any such $\beta$, and if no consumer has two admissible levels, $\beta$ can be any positive, differentiable, positively homogeneous function of degree one.

## Sources

- W. M. Gorman, "Community Preference Fields", *Econometrica* 21(1):63–80, 1953, [doi:10.2307/1906943](https://doi.org/10.2307/1906943).
- W. M. Gorman, "On a Class of Preference Fields", *Metroeconomica* 13(2):53–56, 1961, [doi:10.1111/j.1467-999x.1961.tb00819.x](https://doi.org/10.1111/j.1467-999x.1961.tb00819.x).
