# Mean duration of an M/G/1 busy period

Use the [stable M/G/1 queue and busy-period convention](regeneration-of-mg1-busy-and-idle-periods.md): one work-conserving first-come first-served server, Poisson arrivals of rate $\lambda>0$, independent and identically distributed nonnegative service durations with law $B$ independent of the arrivals, and $0<\mathbb E[B]<\infty$ with $\rho=\lambda\mathbb E[B]<1$. Then the mean duration $\mathbb E[D]$ of a busy period is

$$
\mathbb E[D]=\frac{\mathbb E[B]}{1-\rho}.
$$

The long-run fraction of busy time is $\mathbb E[D]/(\mathbb E[D]+1/\lambda)=\rho$ almost surely. For an exponential service time of rate $\mu$ this gives $\mathbb E[D]=(1/\mu)/(1-\rho)$.

## Depends on

- [Regeneration of busy and idle periods in the M/G/1 queue](regeneration-of-mg1-busy-and-idle-periods.md)

## Proof depends on

- [The embedded Markov chain of the M/G/1 queue](the-embedded-markov-chain-of-the-mg1-queue.md)
- [Poisson arrivals during an independent service time](poisson-arrivals-during-an-independent-service-time.md)
- [Renewal-reward theorem](../../point-processes/renewal-processes/renewal-reward-theorem.md)

## Proof

Let $K$ be the number of customers served in the busy period. It has finite
mean by the stopped-count estimate in the regeneration result. The queue
starts with one customer and ends empty, so

$$
0=1+\sum_{i=1}^{K}(A_i-1).
$$

The event $K\ge i$ is decided before service $i$, whose arrival count $A_i$
has mean $\rho$ given the earlier departures. Since the sum of the expectations
of $\mathbf 1_{\{K\ge i\}}|A_i-1|$ is at most
$(1+\rho)\mathbb E[K]<\infty$, expectations can be taken term by term. Thus
$0=1+(\rho-1)\mathbb E[K]$. For the service times $B_i$, the same
pre-service event is independent of $B_i$. There is no idle time during the
busy period, so

$$
\mathbb E[D]=\mathbb E\!\left[\sum_{i=1}^K B_i\right]=\mathbb E[B]\mathbb E[K].
$$

This proves the mean formula without assuming integrability at the outset or
differentiating a transform. For the time fraction, apply renewal reward
with cycle length $D+I$ and reward $D$. The partial reward in an unfinished
cycle lies between zero and that cycle's busy duration. Substituting
$\mathbb E[I]=1/\lambda$ gives $\rho$.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://www.win.tue.nl/~iadan/queueing.pdf), §7.9, p. 73, equation (7.18); §4.6.1, p. 38, for the busy-time ratio and exponential-service example. The proof above uses the departure-epoch recursion of §7.2 rather than the transform in §7.9.
