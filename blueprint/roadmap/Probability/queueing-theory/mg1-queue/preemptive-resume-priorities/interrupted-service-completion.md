# Completion time after first service

In a stable M/G/1 queue, let the classes have independent Poisson arrivals of rates $\lambda_j>0$ and independent service requirements, independent of arrivals, with class-$j$ law $B_j$ of finite positive mean. The unit-rate server gives strict preemptive-resume priority to smaller class indices, first come first served within each class, without switching time or loss of service.

For a class-$i$ customer let $C_i$ be the elapsed time **from its first entry into service until departure**. It includes interruptions but not the wait before first service. Set $\rho_j=\lambda_j E[B_j]$ and $\sigma_{i-1}=\sum_{j<i}\rho_j$, with $\sigma_0=0$. The mean completion time satisfies

$$
E[C_i]=E[B_i]+\sigma_{i-1}E[C_i],\qquad
E[C_i]=\frac{E[B_i]}{1-\sigma_{i-1}}.
$$

At first service there is no higher-priority work to clear. Let $T_0$ be that instant and $X_0$ the tagged service requirement. For each $n$, set $T_{n+1}=T_n+X_n$ and let $X_{n+1}$ be the higher-priority work arriving in $(T_n,T_{n+1}]$. The lengths $X_n$ give successive portions of the completion time: the server clears one portion's worth of work while arrivals bring the next.

Use the arrival history with each service requirement revealed at its arrival. Each $T_n$ is a stopping time, and $X_n$ is known at $T_n$. By the strong Markov property of the joint marked Poisson input, after $T_n$ the higher-priority arrival streams start afresh, independently of this history, with their original rates and service laws. Thus, conditional on the history at $T_n$, the expected incoming class-$j$ work during the next $X_n$ time units is $\lambda_j X_n E[B_j]$ for $j<i$. In particular $E[X_{n+1}]=\sigma_{i-1}E[X_n]$. Summing the geometric series of mean portion lengths gives $E[C_i]$; for the highest class only $X_0$ contributes.

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Poisson arrivals during an independent service time](../poisson-arrivals-during-an-independent-service-time.md)

## Expansion

- State the strong Markov property for the independent Poisson streams with their service marks: after an almost surely finite stopping time for the joint input history, the shifted marked arrivals are independent of the stopped history and have their original joint law.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, §9.2, p. 92 (generalized service time immediately before eq. (9.5)), applying the successive portions of higher-priority work in §9.1, pp. 90–91, eq. (9.2).
- R. L. Schilling, [*An Introduction to Lévy and Feller Processes*](https://arxiv.org/pdf/1603.00251v2), 2016 course notes, Theorems 3.4 and 4.12 (a compound Poisson process is a Lévy process; its increments after a stopping time are fresh). Here the joint input records each class's count and its cumulative arriving service requirement.
