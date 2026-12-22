# Value of a barrier strategy at its barrier

In [de Finetti's dividend problem](../de-finetti-s-dividend-problem.md) for a spectrally negative Lévy process $X$ with discount rate $q > 0$, let $W^{(q)}$ be the [$q$-scale function](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md) of $X$, assume $W^{(q)}$ is continuously differentiable on $(0, \infty)$, and read $W^{(q)\prime}(0)$ as $\lim_{x \downarrow 0} W^{(q)\prime}(x)$, with $W^{(q)}(0)/W^{(q)\prime}(0) = 0$ when that limit is $+\infty$. For every $a \ge 0$,

$$v_a(a) = \frac{W^{(q)}(a)}{W^{(q)\prime}(a)}.$$

## Depends on

- [De Finetti's dividend problem](../de-finetti-s-dividend-problem.md): $v_a$.
- [Scale functions of a spectrally negative Lévy process](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md): $W^{(q)}$.

## Proof depends on

- [Discounted local time of the reflected process up to its first passage](discounted-local-time-of-the-reflected-process-up-to-its-first-passage.md): for $a > 0$, by spatial homogeneity $v_a(a) = E_0\bigl[\int_0^{\hat\tau_a} e^{-qt}\, dS_t\bigr]$, since under the barrier strategy at $a$ started from $a$ the paid dividends are the running supremum of $X - a$ above $0$ and ruin is the first passage of the reflected process above $a$.

For $a = 0$ the identity reads $v_0(0) = W^{(q)}(0)/W^{(q)\prime}(0)$. Started from $0$ the strategy pays nothing at time $0$, as $L^0_{0+} = 0$. The second source, which assumes throughout that the paths have unbounded variation or that the Lévy measure has a density (its condition (3.3)), treats three cases after the proof of its Proposition 1 and takes the values of $W^{(q)}$ and of its derivative at $0$ from its equation (3.5):

- [Regularity of the negative half-line](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/regularity-of-the-negative-half-line.md): when $X$ has unbounded variation, $X$ started at $0$ is negative at arbitrarily small times, and the controlled surplus is at most $X$; so the ruin time $\sigma^{\pi_0}$ is $0$ almost surely and $v_0(0) = 0$; the numerator $W^{(q)}(0)$ is $0$ as well, and the derivative at $0$ is positive or infinite.
- [Bounded variation and the drift decomposition](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/bounded-variation-and-the-drift-decomposition.md): when $X$ has bounded variation, $X$ is a linear drift of rate $d > 0$ minus a pure jump subordinator, and, with $\nu$ the Lévy measure of $X$, $W^{(q)}(0) = 1/d$, $W^{(q)\prime}(0+) = (q + \nu(-\infty, 0))/d^2$. If $\nu(-\infty, 0) < \infty$, ruin comes at the first jump, which the source notes is an exponential time with mean $1/\nu(-\infty, 0)$, and until then dividends are paid at rate $d$; this gives its equation (3.14), $v_0(0) = d\, E_0\bigl[\int_0^{\sigma^{\pi_0}} e^{-qt}\, dt\bigr] = d/(q + \nu(-\infty, 0))$, which is the quotient. If $\nu(-\infty, 0) = \infty$, the source says only that an approximation gives (3.14), and writes out no argument; it concludes for all three cases that its formula holds at $x = a = 0$ with the derivative at $0$ taken from the right, which is infinite here.

## Sources

- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 3, Proposition 1 (at $x = a$).
- F. Avram, Z. Palmowski and M. R. Pistorius, "On the optimal dividend problem for a spectrally negative Lévy process", *Annals of Applied Probability* 17(1):156–180, 2007, <https://doi.org/10.1214/105051606000000709>, Proposition 1, identity (3.13) in its proof, and the case $a = 0$ after it, equation (3.14); Section 3.1, condition (3.3), the standing assumption of the paper; Section 3.2, equation (3.5) and the sentences after it, for the values at $0$.
