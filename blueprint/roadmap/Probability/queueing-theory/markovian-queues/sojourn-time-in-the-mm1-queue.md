# The sojourn time in the stationary M/M/1 queue

Consider a stationary, work-conserving, first-come first-served single-server queue with Poisson arrivals of rate $\lambda$ and independent, identically distributed exponential service times of rate $\mu$, independent of the arrival process. Assume $0<\lambda<\mu$ and set $\rho=\lambda/\mu$. For a typical arrival, its sojourn time $S$ (from arrival until service completion) is exponential of rate $\mu-\lambda$. Thus $P(S>t)=e^{-(\mu-\lambda)t}$ for $t\ge0$ and $E[S]=1/(\mu-\lambda)$.

## Proof depends on

- [Poisson arrivals see time averages](../poisson-arrivals-see-time-averages.md): a typical arrival sees the stationary queue-length probabilities just before arrival.
- [Stationary law of the M/M/1 queue-length process](stationary-law-of-the-mm1-queue-length-process.md): those probabilities are $(1-\rho)\rho^n$ for $n\ge0$.
- [The memoryless property characterizes the exponential law](../../distributions/continuous/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md): service in progress has a fresh exponential residual time.
- [A geometric sum of independent exponential variables](geometric-sums-of-exponential-service-times.md): the conditional sum of service times mixes to an exponential law.
- [Mean of the exponential law](../../distributions/continuous/exponential-distribution/integral-id-exp-measure.md): the mean is the reciprocal of the rate.

## Proof

Let $N$ be the number of customers in the system just before the tagged arrival, including any customer in service. PASTA and the stationary law give $P(N=n)=(1-\rho)\rho^n$ for $n\ge0$. If $n\ge1$, the remaining service of the customer in service is exponential of rate $\mu$ even given its elapsed service and the observed history. The other $n-1$ customers' services and the tagged customer's own service are fresh and independent of that history and the residual time: service times can be sampled independently at service starts, since first-come first-served service does not use them to order jobs. Later arrivals cannot overtake the tagged customer. Conditional on $N=n$, $S$ therefore has the law of a sum of $n+1$ independent exponentials of rate $\mu$, also for $n=0$, when only the tagged service is needed.

This conditional-law description identifies the marginal law with a sum of $N+1$ exponentials from a sequence independent of the count. The mixing count $N+1$ has success probability $1-\rho$, so the sum has rate $(1-\rho)\mu=\mu-\lambda$.

## Sources

- I. Adan and J. Resing, *Queueing Systems*, lecture notes, Eindhoven University of Technology, <https://www.win.tue.nl/~iadan/queueing.pdf>, §4.3, (4.9), and §4.4, (4.10)–(4.13).
