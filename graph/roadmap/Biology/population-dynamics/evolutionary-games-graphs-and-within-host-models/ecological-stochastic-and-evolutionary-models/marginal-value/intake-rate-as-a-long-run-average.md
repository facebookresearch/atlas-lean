# The intake rate is the long-run average gain of a forager

A forager meets patches of types $i=1,\dots,k$ one after the other. Before the $n$th patch, $n=1,2,\dots$, it travels for a time $T_n\ge0$, and the $n$th patch has the type $I_n$. It stays for the fixed time $t_i\ge0$ in every patch of type $i$; the gain from the first $s$ time units in the patch is $g_i(s)$, where $g_i\colon[0,\infty)\to[0,\infty)$ is nondecreasing with $g_i(0)=0$, and there is no gain during travel. Suppose that the pairs $(T_1,I_1),(T_2,I_2),\dots$ are independent and identically distributed, with $P(I_1=i)=p_i$ and $0<\mathbb E\,T_1=\tau<\infty$. Then the total gain $G(t)$ up to time $t$ satisfies, almost surely,

$$
\lim_{t\to\infty}\frac{G(t)}t=\frac{\sum_ip_i\,g_i(t_i)}{\tau+\sum_ip_i\,t_i},
$$

which is the [long-run intake rate](intake-rate.md) $E(t_1,\dots,t_k)$. The travel time and the type of the same patch need not be independent.

## Depends on

- [Long-run intake rate](intake-rate.md)

## Proof depends on

- [Strong law of large numbers](../../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)
- [Renewal-reward theorem](../../../../../Probability/point-processes/renewal-processes/renewal-reward-theorem.md)

## Expansion

A good expansion compares the gain up to time $t$ with the gains at the ends of the last completed patch and of the next one, and applies the strong law to the lengths and the gains of the cycles.

## Related topics

- [Renewal–reward theorem for cycles of finite mean length](../../../../../Chemistry/chemical-kinetics/ergodic-theorem-for-complex-balanced-reaction-ne/ae-tendsto-occupation-div.md): the same limit for the time average of a bounded function of a process. Here the gain in a patch need not have a bounded rate.

## Sources

- ATLAS, [Renewal-reward theorem](../../../../../Probability/point-processes/renewal-processes/renewal-reward-theorem.md). The statement is its application to the forager, derived here.
