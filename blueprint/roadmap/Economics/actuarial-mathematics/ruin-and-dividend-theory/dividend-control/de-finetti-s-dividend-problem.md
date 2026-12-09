# De Finetti's dividend problem

Let $X$ be a [spectrally negative Lévy process](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/spectrally-negative-levy-process.md) on a filtered probability space, with laws $P_x$ under which $X_0 = x$; it models the surplus of an insurer before dividends. A dividend strategy $\pi$ is a nondecreasing, left-continuous adapted process $L^\pi = (L^\pi_t)_{t \ge 0}$ with $L^\pi_0 = 0$, the cumulative dividends paid; the controlled surplus is $U^\pi_t = X_t - L^\pi_t$ and the ruin time is $\sigma^\pi = \inf\{t > 0 : U^\pi_t < 0\}$. The strategy is admissible if no dividend payment causes ruin, $L^\pi_{t+} - L^\pi_t \le U^\pi_t$ for $t < \sigma^\pi$. For a discount rate $q > 0$ the value of $\pi$ is

$$v_\pi(x) = E_x\Bigl[\int_{[0, \sigma^\pi)} e^{-qt}\, dL^\pi_t\Bigr],$$

so that $v_\pi(x) = 0$ for $x < 0$, and the optimal value is $v^*(x) = \sup_\pi v_\pi(x)$ over admissible $\pi$. The barrier strategy $\pi_a$ at level $a \ge 0$ pays $L^a_0 = 0$ and $L^a_t = \bigl(\sup_{0 \le s < t} X_s - a\bigr) \vee 0$ for $t > 0$; its value is written $v_a$. Its admissibility is the separate node [Barrier strategies are admissible](barrier-strategies-in-de-finetti-s-problem/barrier-strategies-are-admissible.md).

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/spectrally-negative-levy-process.md): the surplus process.
- [Lévy process](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/levy-process.md): the filtration and the laws $P_x$.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 2.
- F. Avram, Z. Palmowski and M. R. Pistorius, "On the optimal dividend problem for a spectrally negative Lévy process", *Annals of Applied Probability* 17(1):156–180, 2007, <https://doi.org/10.1214/105051606000000709>, Section 2.
