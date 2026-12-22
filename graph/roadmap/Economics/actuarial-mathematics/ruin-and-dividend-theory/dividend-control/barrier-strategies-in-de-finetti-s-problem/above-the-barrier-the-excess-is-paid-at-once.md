# Above the barrier, the excess is paid at once

In [de Finetti's dividend problem](../de-finetti-s-dividend-problem.md) for a spectrally negative Lévy process $X$ with discount rate $q > 0$, for every $a \ge 0$ and $x > a$ the barrier strategy pays $x - a$ at time $0$ and then behaves as started from $a$:

$$v_a(x) = x - a + v_a(a).$$

## Depends on

- [De Finetti's dividend problem](../de-finetti-s-dividend-problem.md): the barrier strategy and its value $v_a$, which counts the payment $L^a_{0+}$ made at time $0$ and then the integral over $(0, \sigma^{\pi_a})$.

## Proof depends on

- [Lévy process](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/levy-process.md): under $P_x$ the process $X$ is distributed as $x + X$ is under $P_0$, so $X' = X - (x - a)$ under $P_x$ has the law of $X$ under $P_a$, with the same filtration. Under $P_x$, for $t > 0$, $\sup_{0 \le s < t} X_s \ge X_0 = x > a$, so $L^a_t = \sup_{0 \le s < t} X_s - a$ $= (x - a) + \bigl(\sup_{0 \le s < t} X'_s - a\bigr) \vee 0$, using $\sup_{s < t} X'_s \ge a$. Hence $L^a_{0+} = x - a$, the dividends after time $0$ are the barrier-$a$ dividends $L'$ of $X'$, and the controlled surplus $X_t - L^a_t = X'_t - L'_t$ and the ruin time $\sigma = \sigma^{\pi_a}$ are those of $X'$ under $\pi_a$; write $\sigma'$ for the ruin time of $X'$ under $\pi_a$, so $\sigma' = \sigma$. So $L^a_{0+} + \int_{(0, \sigma)} e^{-qt}\, dL^a_t$ $= (x - a) + L'_{0+} + \int_{(0, \sigma')} e^{-qt}\, dL'_t$, because $L'_{0+} = 0$ and $L^a - L'$ is constant on $(0, \infty)$; the $P_x$-expectation of the right side is $x - a + v_a(a)$.

## Sources

- F. Avram, Z. Palmowski and M. R. Pistorius, "On the optimal dividend problem for a spectrally negative Lévy process", *Annals of Applied Probability* 17(1):156–180, 2007, <https://doi.org/10.1214/105051606000000709>, Section 3.3 (the description of $L^a$ for $U_0 = x > a$: a jump of size $x - a$ at time $0$ and the same structure afterwards).
- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 3, Proposition 1 (the branch $x > a$).
