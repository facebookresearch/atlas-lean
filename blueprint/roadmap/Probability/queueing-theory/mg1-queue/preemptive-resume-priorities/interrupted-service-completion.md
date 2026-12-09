# Completion time after first service

In a stable M/G/1 queue, let the classes have independent Poisson arrivals of rates $\lambda_j>0$ and independent service requirements, independent of arrivals, with class-$j$ law $B_j$ of finite positive mean. The unit-rate server gives strict preemptive-resume priority to smaller class indices, first come first served within each class, without switching time or loss of service.

For a class-$i$ customer let $C_i$ be the elapsed time **from its first entry into service until departure**. It includes interruptions but not the wait before first service. Set $\rho_j=\lambda_j E[B_j]$ and $\sigma_{i-1}=\sum_{j<i}\rho_j$, with $\sigma_0=0$. The mean completion time satisfies

$$
E[C_i]=E[B_i]+\sigma_{i-1}E[C_i],\qquad
E[C_i]=\frac{E[B_i]}{1-\sigma_{i-1}}.
$$

At first service there is no higher-priority work to clear. Start with the tagged customer's service requirement. During that much elapsed time, higher-priority arrivals bring the next portion of work; during the time needed for that portion, further arrivals bring the next. Each portion has mean $\sigma_{i-1}$ times the preceding mean, so the mean length of the busy period started by the tagged service is the sum of a geometric series. For the highest class there are no interruptions.

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Poisson arrivals during an independent service time](../poisson-arrivals-during-an-independent-service-time.md)

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, §9.2, p. 92 (generalized service time immediately before eq. (9.5)), applying the successive portions of higher-priority work in §9.1, pp. 90–91, eq. (9.2).
