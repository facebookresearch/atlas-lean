# Bewley–Huggett–Aiyagari income-fluctuation problem

The Bewley–Huggett–Aiyagari income-fluctuation problem models an infinitely lived household facing uninsurable idiosyncratic labor-income shocks and trading only a single risk-free asset subject to an exogenous borrowing limit.

An **income-fluctuation problem** consists of:

- a finite nonempty set $S$ of idiosyncratic labor-income states with strictly positive earnings $y(s) > 0$ for all $s \in S$ and an irreducible transition matrix $\Pi$ on $S$;
- a discount factor $\beta \in (0, 1)$, a constant gross interest rate $R = 1 + r > 0$, a wage $w > 0$, and an exogenous borrowing limit $\underline{a} \le 0$ satisfying the strict feasibility bound

    $$
    R \underline{a} + w \min_{s \in S} y(s) > \underline{a}
    $$

    (equivalently, $\underline{a} > -w \min_{s \in S} y(s) / r$ whenever $r > 0$, ensuring strictly positive consumption is feasible even at the lowest income and lowest asset state);
- a strictly increasing, strictly concave, continuously differentiable utility function $u : (0, \infty) \to \mathbb{R}$ satisfying $\lim_{c \downarrow 0} u'(c) = \infty$.

Given current asset holdings $a \ge \underline{a}$ and income state $s \in S$, next-period assets $a'$ must satisfy $a' \in [\underline{a}, R a + w y(s))$ so that consumption $c = R a + w y(s) - a' > 0$. The household maximizes expected discounted utility $\mathbb{E}_0 \sum_{t=0}^{\infty} \beta^t u(c_t)$ over adapted feasible plans.

## Depends on

- [Infinite-horizon discounted dynamic programming problem](../recursive-dynamic-programming/discounted-dynamic-programming-problem.md)
- [Feasible consumption under a borrowing limit](../../borrowing-constraints-and-consumption/borrowing-feasible.md)

## Proof depends on

None.

## Sources

- Truman Bewley, "The Permanent Income Hypothesis: A Theoretical Formulation", *Journal of Economic Theory* 16(2):252–292, 1977, [doi:10.1016/0022-0531(77)90009-6](https://doi.org/10.1016/0022-0531(77)90009-6), Section 2 (pp. 254–258).
- Mark Huggett, "The risk-free rate in heterogeneous-agent incomplete-insurance economies", *Journal of Economic Dynamics and Control* 17(5–6):953–969, 1993, [doi:10.1016/0165-1889(93)90024-M](https://doi.org/10.1016/0165-1889(93)90024-M), Section 2 and Theorem 1 (pp. 955–958).
- S. Rao Aiyagari, "Uninsured Idiosyncratic Risk and Aggregate Saving", *The Quarterly Journal of Economics* 109(3):659–684, 1994, [doi:10.2307/2118417](https://doi.org/10.2307/2118417), Section II (pp. 661–666).
