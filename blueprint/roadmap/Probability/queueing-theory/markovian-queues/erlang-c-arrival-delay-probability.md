# Erlang-C probability that an arriving customer waits

Consider a first-come, first-served M/M/$s$ queue with an unlimited waiting room, $s\ge 1$ servers, Poisson arrivals of rate $0<\lambda<s\mu$, and independent exponential service times of rate $\mu>0$, independent of the arrivals. Let $T_k$ be the $k$-th arrival time, $X(t)$ the number in the system, and $W_k$ the time from arrival $k$ until its service starts. From any fixed initial queue length, the long-run fraction of arrivals that wait is the stationary busy probability $\Pi_W$:

$$
\lim_{m\to\infty}\frac{1}{m}\sum_{k=1}^m \mathbf 1_{\{W_k>0\}}
=\sum_{n\ge s}\pi_n=\Pi_W \qquad\text{almost surely.}
$$

This is the delay probability for a typical arriving customer in steady state. An arrival waits exactly when $X(T_k-)\ge s$: it sees the queue **before** it joins. The time average of $\mathbf 1_{\{X(t)\ge s\}}$ converges to $\Pi_W$ by the continuous-time ergodic theorem. Future Poisson increments are independent of the past arrivals and service history, so PASTA applies to this bounded indicator and gives the same limit at arrivals. At $\lambda=0$ there are no arriving customers and hence no arrival fraction, even though the stationary busy probability is zero.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [All servers busy and mean number waiting in the stationary M/M/s queue](stationary-busy-probability-and-mean-queue-length.md): the value $\Pi_W$ at a fixed time in equilibrium.

## Proof depends on

- [Time averages of the stable M/M/s queue-length process](time-averages-of-the-mms-queue-length-process.md): gives the almost-sure time fraction with all servers busy.
- [Poisson arrivals see time averages](../poisson-arrivals-see-time-averages.md): identifies that fraction with the fraction seen immediately before arrivals.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://www.win.tue.nl/~iadan/queueing.pdf), Eindhoven University of Technology lecture notes, §§5.1–5.2, formulas (5.1)–(5.3).
- K. Sigman, *Continuous-time Markov chains* (2009), §1.15, Theorem 1.3 (PASTA under lack of anticipation).
