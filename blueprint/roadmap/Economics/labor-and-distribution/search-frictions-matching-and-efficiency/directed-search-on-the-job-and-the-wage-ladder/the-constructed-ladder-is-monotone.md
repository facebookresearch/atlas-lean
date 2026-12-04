
# The constructed ladder is monotone

Let $M \ge 2$ and consider [the ladder constructed from the top hiring probability](the-ladder-constructed-from-the-top-hiring-probability.md) at $(M, h_M)$, with $r + \sigma > 0$, $\lambda_1 > 0$ and $(r + \sigma)/\lambda_1 > f(\bar a)/\bar a$ (the second half of Assumption 1). If $0 < h_M \le 1 - e^{-\bar a}$, that is $a_M \le \bar a$, then the construction is defined at $(M, h_M)$, and for all $2 \le i \le M$:

1. $a_{i-1} < a_i \le \bar a$, $h_{i-1} < h_i$ and $q_{i-1} > q_i$;
2. $(r + \sigma)/\lambda_1 > f(a_{i-1})/a_{i-1}$;
3. $a_{i-1} > a_i - \ln(1 + a_i)$.

## Depends on

- [The ladder constructed from the top hiring probability](the-ladder-constructed-from-the-top-hiring-probability.md)

## Proof depends on

- [Monotonicity of the urn-ball share functions](monotonicity-of-the-urn-ball-share-functions.md): $f(a)/a$ is strictly increasing, and $g' < 0$ where $(r + \sigma)/\lambda_1 > f(a)/a$.
- [Properties of the urn-ball probabilities](properties-of-the-urn-ball-probabilities.md): $h$ is strictly increasing, $q$ strictly decreasing, $h = a q$, $C q/f = C/(e^{a} - 1 - a)$ and $e^{\bar a} - 1 - \bar a = C/S$.
- Mathlib (pinned), `strictMonoOn_of_deriv_pos` and `strictAntiOn_of_deriv_neg` in `Mathlib/Analysis/Calculus/Deriv/MeanValue.lean`: $g$ is strictly decreasing on $(0, \bar a]$, where its derivative is negative.

Write $P_i = r + \sigma + \lambda_1 q_{i+1}$, so $P_M = r + \sigma$, and $T_{i+1} = \lambda_1 q_{i+1}/f_{i+1}$ for $i < M$, $T_{M+1} = \lambda_1 S/C$. *Two identities.* Subtracting consecutive wage formulas gives, for $2 \le i \le M$,

$$w_i - w_{i-1} = \frac{(r + \sigma + \lambda_1 q_i)\, C}{f_i} - C\, T_{i+1}.$$

Since $y - w_i = P_i C/h_i$ at every defined rung (for $i = M$ by the top-rung formula), adding $w_i - w_{i-1}$ gives

$$\frac{y - w_{i-1}}{C} = \frac{P_i}{h_i} + \frac{r + \sigma + \lambda_1 q_i}{f_i} - T_{i+1}, \qquad (\ast)$$

and $h_{i-1} = P_{i-1} C/(y - w_{i-1})$ with $P_{i-1} = r + \sigma + \lambda_1 q_i$. So $h_{i-1} < h_i$ exactly when the right side of $(\ast)$ exceeds $P_{i-1}/h_i$; then $y - w_{i-1} > 0$ and $0 < h_{i-1} < h_i < 1$.

*Part 1, top step ($i = M$).* Using $q_M/h_M = 1/a_M$, $q_M/f_M = 1/(e^{a_M} - 1 - a_M)$ and $S/C = 1/(e^{\bar a} - 1 - \bar a)$, the right side of $(\ast)$ minus $P_{M-1}/h_M$ is

$$\lambda_1 \Bigl( \frac{1}{e^{a_M} - 1 - a_M} - \frac{1}{e^{\bar a} - 1 - \bar a} \Bigr) + \Bigl( \frac{r + \sigma}{f_M} - \frac{\lambda_1}{a_M} \Bigr).$$

The first bracket is nonnegative because $a_M \le \bar a$. The second is positive because $f(a)/a$ is increasing, so $(r + \sigma)/\lambda_1 > f(\bar a)/\bar a \ge f(a_M)/a_M$. Hence $h_{M-1} < h_M$.

*Part 1, induction.* Suppose $h_{i-1} < h_i$ and $a_i \le \bar a$ for some $3 \le i \le M$. By $(\ast)$ at $i - 1$, $h_{i-2} < h_{i-1}$ exactly when

$$0 < \frac{P_{i-1}}{h_{i-1}} - \frac{\lambda_1 q_i}{f_i} + g(a_{i-1}).$$

Since $h_{i-1} < h_i$, the first term exceeds $P_{i-1}/h_i$. Since $(r + \sigma)/\lambda_1 > f(a)/a$ on $(0, \bar a]$, $g$ is strictly decreasing there, and $a_{i-1} < a_i \le \bar a$ gives $g(a_{i-1}) > g(a_i)$. So the right side exceeds

$$\frac{P_{i-1}}{h_i} - \frac{\lambda_1 q_i}{f_i} + P_{i-1} \Bigl( \frac{1}{f_i} - \frac{1}{h_i} \Bigr) = \frac{r + \sigma}{f_i} > 0.$$

The orders of $a$ and $q$ follow because $h$ is increasing and $q$ decreasing.

*Part 2.* $a_{i-1} < \bar a$ and $f(a)/a$ is increasing.

*Part 3.* Since $h$ is increasing, the claim is $h_{i-1} > h(a_i - \ln(1 + a_i))$, where $a_i - \ln(1 + a_i) > 0$. Computing, $h(a - \ln(1 + a)) = (e^{a} - 1 - a)/e^{a}$ and

$$\frac{1}{f(a)} - \frac{1}{h(a - \ln(1 + a))} = -\frac{1}{h(a)}.$$

So by $(\ast)$ the claim is equivalent to $P_i/h_i - T_{i+1} - P_{i-1}/h_i < 0$. For $i < M$ this is $-\lambda_1 (q_i - q_{i+1})/h_i - \lambda_1 q_{i+1}/f_{i+1} < 0$, true because $q_i > q_{i+1}$ by part 1. For $i = M$ it is $-\lambda_1 q_M/h_M - \lambda_1 S/C < 0$.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- [the monotonicity of the urn-ball share functions](monotonicity-of-the-urn-ball-share-functions.md) is proved (proof prerequisite).

## Sources
- A. Delacroix and S. Shi, "Directed search on the job and the wage ladder", *International Economic Review* 47(2):651–699, 2006, <https://doi.org/10.1111/j.1468-2354.2006.00392.x> (version read: the typeset journal article): Section 4.3, Proposition 2, (32)–(34), and its proof in Appendix C with (C.1) and (C.2). The source states the proposition for $h_M$ satisfying (24); parts 1–3 use only its upper bound. That the construction is defined is implicit in the source and is shown here. The comparative statics (35) are on [their own page](the-constructed-ladder-rises-with-the-top-hiring-probability.md).
