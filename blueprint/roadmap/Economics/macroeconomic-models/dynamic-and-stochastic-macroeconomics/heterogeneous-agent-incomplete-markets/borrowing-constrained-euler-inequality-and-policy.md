# Optimal savings policy and borrowing-constrained Euler inequality

In Huggett's two-state CRRA income-fluctuation problem on $[\underline{a}, \infty) \times S$ with $\sigma > 1$, strictly positive transition probabilities, and strict feasibility $R \underline{a} + w y_L > \underline{a}$, there exists a unique bounded continuous concave $C^1$ value function and continuous monotone savings policy satisfying the borrowing-constrained Euler inequality.

Let $(S, y, \Pi, \beta, R, w, \underline{a}, u)$ be a [Bewley–Huggett–Aiyagari household problem](bewley-huggett-aiyagari-household-problem.md) with two earnings states $S = \{L, H\}$ ($0 < y_L < y_H$), strictly positive transition matrix $\Pi(s, s') > 0$ for all $s, s' \in S$, $\beta \in (0, 1)$, $R > 0$, CRRA utility $u(c) = c^{1-\sigma}/(1-\sigma)$ with $\sigma > 1$, and strict feasibility $R \underline{a} + w y_L > \underline{a}$.

The page assumes a strictly positive transition matrix; Huggett's Theorem 1 has no condition on the transition probabilities.

**Theorem (follows from Huggett 1993, Theorem 1; Aiyagari 1994).**

1. There exists a unique bounded continuous value function $v \in C_b([\underline{a}, \infty) \times S)$ solving the stochastic Bellman equation

    $$
    v(a, s) = \max_{a' \in [\underline{a}, R a + w y(s)]} \left\{ u\bigl(R a + w y(s) - a'\bigr) + \beta \sum_{s' \in S} \Pi(s, s') v(a', s') \right\}.
    $$

2. For each $s \in S$, $v(\cdot, s)$ is strictly increasing, strictly concave, and continuously differentiable on $(\underline{a}, \infty)$ with envelope derivative $v_a(a, s) = R u'(c(a, s))$.
3. The optimal asset policy $a'(a, s)$ and consumption policy $c(a, s) = R a + w y(s) - a'(a, s) > 0$ are single-valued and continuous, and $a'(a, s)$ is nondecreasing in $a$ (strictly increasing wherever $a'(a, s) > \underline{a}$).
4. At every state $(a, s) \in [\underline{a}, \infty) \times S$, the Kuhn–Tucker Euler inequality holds:

    $$
    u'\bigl(c(a, s)\bigr) \ge \beta R \sum_{s' \in S} \Pi(s, s') u'\bigl(c(a'(a, s), s')\bigr),
    $$

    with equality whenever the borrowing constraint is slack ($a'(a, s) > \underline{a}$).

**Proof sketch.** Although $u(c) \to -\infty$ as $c \downarrow 0$ for $\sigma > 1$, strict feasibility $R\underline{a} + w y_L > \underline{a}$ bounds consumption strictly away from zero at $a' = \underline{a}$ and makes the value function bounded below (and bounded above by $0$). Huggett (Theorem 1) applies contraction mapping on $C_b([\underline{a}, \infty) \times S)$ to obtain a unique bounded continuous $v$ inheriting strict monotonicity and strict concavity across states $s \in S$. Benveniste–Scheinkman gives $v_a(a, s) = R u'(c(a, s))$, and the first-order condition for $a' \ge \underline{a}$ yields the complementary-slackness Euler inequality (Aiyagari 1994, footnote 20).

## Depends on

- [Bewley–Huggett–Aiyagari income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md)

## Proof depends on

- [Bewley–Huggett–Aiyagari income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md)
- [Blackwell's sufficient conditions for a contraction](../recursive-dynamic-programming/blackwell-sufficiency-conditions-for-contraction.md)
- [Bellman fixed point and the principle of optimality](../recursive-dynamic-programming/bellman-fixed-point-and-principle-of-optimality.md)
- [Concavity and monotonicity of the Bellman value function](../recursive-dynamic-programming/concavity-and-monotonicity-of-the-value-function.md)
- [Benveniste–Scheinkman envelope theorem](../recursive-dynamic-programming/benveniste-scheinkman-envelope-theorem.md)
- [Euler inequality under a borrowing limit](../../borrowing-constraints-and-consumption/euler-inequality.md)

## Sources

- Mark Huggett, "The risk-free rate in heterogeneous-agent incomplete-insurance economies", *Journal of Economic Dynamics and Control* 17(5–6):953–969, 1993, [doi:10.1016/0165-1889(93)90024-M](https://doi.org/10.1016/0165-1889(93)90024-M), Section 3, Theorem 1 (pp. 957–958).
- S. Rao Aiyagari, "Uninsured Idiosyncratic Risk and Aggregate Saving", *The Quarterly Journal of Economics* 109(3):659–684, 1994, [doi:10.2307/2118417](https://doi.org/10.2307/2118417), Section II.A and footnote 20 (pp. 663–669).
