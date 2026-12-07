# Value of a barrier strategy at its barrier

In [de Finetti's dividend problem](../de-finetti-s-dividend-problem.md) for a spectrally negative Lévy process $X$ with discount rate $q > 0$, let $W^{(q)}$ be the [$q$-scale function](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md) of $X$, assume $W^{(q)}$ is continuously differentiable on $(0, \infty)$, and read $W^{(q)\prime}(0)$ as $\lim_{x \downarrow 0} W^{(q)\prime}(x)$, with $W^{(q)}(0)/W^{(q)\prime}(0) = 0$ when that limit is $+\infty$. For every $a \ge 0$,

$$v_a(a) = \frac{W^{(q)}(a)}{W^{(q)\prime}(a)}.$$

## Depends on

- [De Finetti's dividend problem](../de-finetti-s-dividend-problem.md): $v_a$.
- [Scale functions of a spectrally negative Lévy process](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md): $W^{(q)}$.

## Proof depends on

- [Discounted local time of the reflected process up to its first passage](discounted-local-time-of-the-reflected-process-up-to-its-first-passage.md): for $a > 0$, by spatial homogeneity $v_a(a) = E_0\bigl[\int_0^{\hat\tau_a} e^{-qt}\, dS_t\bigr]$, since under the barrier strategy at $a$ started from $a$ the paid dividends are the running supremum of $X - a$ above $0$ and ruin is the first passage of the reflected process above $a$.

For $a = 0$ both sides are $0$ under the stated convention: if $X$ has unbounded variation the controlled surplus is ruined at once, and if $X$ has bounded variation the dividends are paid at the rate of the drift until an exponential ruin time, which gives $W^{(q)}(0)/W^{(q)\prime}(0)$ with $W^{(q)\prime}(0) = \lim_{x \downarrow 0} W^{(q)\prime}(x)$.

## Sources

- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 3, Proposition 1 (at $x = a$).
- F. Avram, Z. Palmowski and M. R. Pistorius, "On the optimal dividend problem for a spectrally negative Lévy process", *Annals of Applied Probability* 17(1):156–180, 2007, <https://doi.org/10.1214/105051606000000709>, Proposition 1, identity (3.13) in its proof, and the case $a = 0$ after it, equation (3.14).
