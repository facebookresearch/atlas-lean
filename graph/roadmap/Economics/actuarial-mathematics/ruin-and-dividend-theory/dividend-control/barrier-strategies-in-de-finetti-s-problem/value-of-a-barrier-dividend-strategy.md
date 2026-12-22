# Value of a barrier dividend strategy

In [de Finetti's dividend problem](../de-finetti-s-dividend-problem.md) for a spectrally negative Lévy process $X$ with discount rate $q > 0$, let $W^{(q)}$ be the [$q$-scale function](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md) of $X$, and assume $W^{(q)}$ is continuously differentiable on $(0, \infty)$; read $W^{(q)\prime}(0)$ as $\lim_{x \downarrow 0} W^{(q)\prime}(x)$, and a quotient by $W^{(q)\prime}(0)$ as $0$ when that limit is $+\infty$. Then for every $a \ge 0$ the value of the barrier strategy at $a$ is

$$v_a(x) = \begin{cases} \dfrac{W^{(q)}(x)}{W^{(q)\prime}(a)}, & x \le a, \\[2ex] x - a + \dfrac{W^{(q)}(a)}{W^{(q)\prime}(a)}, & x > a. \end{cases}$$

## Depends on

- [De Finetti's dividend problem](../de-finetti-s-dividend-problem.md): the barrier strategy and its value $v_a$.
- [Scale functions of a spectrally negative Lévy process](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md): $W^{(q)}$.

## Proof depends on

- [Value of a barrier strategy at its barrier](value-of-a-barrier-strategy-at-its-barrier.md): $v_a(a) = W^{(q)}(a)/W^{(q)\prime}(a)$, the case $x = a$.
- [Above the barrier, the excess is paid at once](above-the-barrier-the-excess-is-paid-at-once.md): with the previous item, the branch $x > a$.
- [Below the barrier, the barrier value factors at the barrier](below-the-barrier-the-barrier-value-factors-at-the-barrier.md): for $a > 0$ and $0 \le x < a$, $v_a(x)$ $= E_x[e^{-q\tau_a^+} \mathbf 1_{\{\tau_a^+ < \tau_0^-\}}]\, v_a(a)$.
- [Exit identities for an interval](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/two-sided-exit-identities.md): the upward exit identity gives that factor as $W^{(q)}(x)/W^{(q)}(a)$, so $v_a(x) = W^{(q)}(x)/W^{(q)\prime}(a)$.
- [Scale functions are nondecreasing and positive](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-functions-are-nondecreasing-and-positive.md): $W^{(q)}(a) > 0$ for $a > 0$, so the quotient is defined. For $x < 0$ the controlled surplus is negative at once, so the ruin time $\sigma^{\pi_a}$ is $0$ by right-continuity, and the payment at time $0$ is $L^a_{0+} = (x - a) \vee 0 = 0$; hence $v_a(x) = 0 = W^{(q)}(x)/W^{(q)\prime}(a)$, as $W^{(q)}$ vanishes on $(-\infty, 0)$.

## Sources

- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Proposition 1 (both branches, $a \ge 0$).
- F. Avram, Z. Palmowski and M. R. Pistorius, "On the optimal dividend problem for a spectrally negative Lévy process", *Annals of Applied Probability* 17(1):156–180, 2007, <https://doi.org/10.1214/105051606000000709>, Proposition 1 (for $a > 0$ and $x \in [0, a]$); Section 3.3, the paragraph after the proof of Proposition 1 (the formula at $x = a = 0$, with the derivative at $0$ taken from the right); Section 3.2, equation (3.5) and the sentences after it (that derivative, which can be infinite). For bounded variation with an infinite Lévy measure the source keeps the formula and does not write the value of the quotient; this page reads a quotient by an infinite derivative as $0$.
