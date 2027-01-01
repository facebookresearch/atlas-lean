# Under Nash reversion, emissions below the Nash level resist one-period deviations when countries are patient

In the setting of [global and domestic social costs of carbon](global-and-domestic-social-costs-of-carbon-in-efficient-and-nash-emissions.md), with $n \ge 2$ countries and every $\alpha_i > 0$, assume that a Nash equilibrium $\hat x$ exists. The stage game is repeated in periods $t = 1, 2, \dots$, with common discount factor $\delta \in (0, 1)$. Consider the *Nash reversion* strategies supporting a stationary profile $x = (x_1, \dots, x_n)$: every country plays $x$ until some country deviates, and everyone plays the Nash profile $\hat x$ forever after. Write $v_i(y_i, x_{-i}) = B_i(y_i) - \alpha_i(y_i + X_{-i})$.

**Theorem.**

1. *(Best stage response.)* Against $x_{-i}$, country $i$'s best response in the stage game is $\hat x_i$, whatever $x_{-i}$ is.
2. *(One-period deviations.)* Country $i$ does not gain from deviating in one period and then facing reversion if and only if

    $$
    \frac{1 - \delta}{\delta}\big(v_i(\hat x_i, x_{-i}) - v_i(x)\big) \le v_i(x) - v_i(\hat x).
    $$

3. *(Patience.)* If $v_i(x) > v_i(\hat x)$ for every $i$, there is $\bar\delta < 1$ such that for $\delta \ge \bar\delta$ no country gains from such a deviation. This applies to $x = \hat x + \varepsilon\,\mathbf 1$, with $\mathbf 1 = (1, \dots, 1)$, for every small enough $\varepsilon < 0$, since the derivative of $v_i(\hat x + \varepsilon\mathbf 1)$ in $\varepsilon$ at $0$ is $\alpha_i(1 - n) < 0$. It also applies to an efficient profile $x^\ast$, if there is one, when $v_i(x^\ast) > v_i(\hat x)$ for every $i$.
4. *(Nash play.)* Playing $\hat x$ in every period is immune to one-period deviations for every $\delta$.

**Proof.** *Part 1* is part 2 of the efficiency page: $v_i(\cdot, x_{-i})$ is maximized at $\hat x_i$ for every $x_{-i}$.

*Part 2.* Conformity yields $v_i(x)/(1 - \delta)$. Deviating once yields at most $v_i(\hat x_i, x_{-i}) + \delta v_i(\hat x)/(1 - \delta)$. If $x_i \ne \hat x_i$, this is attained by the deviation to $\hat x_i$. If $x_i = \hat x_i$, playing $\hat x_i$ is not a deviation, and the bound is the supremum over the other actions $y_i \ne x_i$, because the set of actions is open and $v_i(\cdot, x_{-i})$ is continuous. In both cases no deviation is profitable if and only if conformity yields at least this bound. Rearranging the comparison and multiplying by $(1 - \delta)/\delta$ gives the inequality.

*Part 3.* The left side is nonnegative by part 1 and tends to $0$ as $\delta \to 1$, while the right side is a fixed positive number for each of the finitely many countries. The derivative of

$$
v_i(\hat x + \varepsilon\mathbf 1) = B_i(\hat x_i + \varepsilon) - \alpha_i(\hat X + n\varepsilon)
$$

at $\varepsilon = 0$ is $B_i'(\hat x_i) - n\alpha_i = \alpha_i(1 - n)$. So $v_i(\hat x + \varepsilon\mathbf 1) > v_i(\hat x)$ for small $\varepsilon < 0$.

*Part 4.* With $x = \hat x$ both sides vanish.

This is the source's Section 4.2, equations (10)–(12). Its statement that (11) is necessary and sufficient for a subgame perfect equilibrium uses the one-shot deviation principle for discounted repeated games. That principle is not restated here, so this page is phrased in terms of one-period deviations. Its remark that transfers with $v_i^\ast - \hat v_i + \tau_i > 0$ also support $x^\ast$ follows from part 3 applied to the payoffs with transfers.

## Depends on

- [Global and domestic social costs of carbon in efficient and Nash emissions](global-and-domestic-social-costs-of-carbon-in-efficient-and-nash-emissions.md)

## Proof depends on

None beyond the page linked under Depends on.

## Sources

- M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the Association of Environmental and Resource Economists* 5(3):673–694, 2018, <https://doi.org/10.1086/697241>; version of record (author-hosted copy of the published article): Section 4.2, equations (10)–(12), printed pp. 683–685.
