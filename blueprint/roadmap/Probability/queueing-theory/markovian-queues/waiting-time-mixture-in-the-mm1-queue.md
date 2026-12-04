# The waiting-time mixture in the stationary M/M/1 queue

In the stationary first-come first-served M/M/1 model of [the sojourn-time theorem](sojourn-time-in-the-mm1-queue.md), let $0<\lambda<\mu$, let $\rho=\lambda/\mu$, and let $W$ be the time from arrival until the typical arriving customer's service starts. Then

$$
P(W=0)=1-\rho,\qquad P(W>t)=\rho e^{-(\mu-\lambda)t}\quad(t\ge0).
$$

In particular, conditional on $W>0$, the waiting time has the exponential law of rate $\mu-\lambda$, and $E[W]=\rho/(\mu-\lambda)$.

## Depends on

- [The sojourn time in the stationary M/M/1 queue](sojourn-time-in-the-mm1-queue.md): the stationary customer-level model and the convention for time spent in the system.

## Proof depends on

- [Poisson arrivals see time averages](../poisson-arrivals-see-time-averages.md): the arrival sees the stationary pre-arrival queue-length law.
- [Stationary law of the M/M/1 queue-length process](stationary-law-of-the-mm1-queue-length-process.md): the geometric state probabilities.
- [The memoryless property characterizes the exponential law](../../distributions/continuous/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md): the residual service of the customer in progress is exponential.
- [A geometric sum of independent exponential variables](geometric-sums-of-exponential-service-times.md): the positive waiting time is a mixture over a positive-integer geometric count.
- [Mean of the exponential law](../../distributions/continuous/exponential-distribution/integral-id-exp-measure.md): the mean of the positive component.

## Proof

Write $N$ for the pre-arrival number in the system, including the one in service if there is one. As in the sojourn-time calculation, $P(N=n)=(1-\rho)\rho^n$, and conditional on $N=n\ge1$ the residual service followed by the remaining $n-1$ services ahead gives a sum of $n$ independent exponentials of rate $\mu$. It does not include the tagged customer's service. When $N=0$ the wait is zero; otherwise the wait is positive almost surely.

Since $P(N\ge1)=\rho$, the conditional count given $N\ge1$ has probabilities $(1-\rho)\rho^{n-1}$ for $n\ge1$. Mixing the conditional sum laws gives an exponential of rate $(1-\rho)\mu$ on this event. The atom and the tail follow, and the mean is $\rho$ times the exponential mean.

## Sources

- I. Adan and J. Resing, *Queueing Systems*, lecture notes, Eindhoven University of Technology, <https://www.win.tue.nl/~iadan/queueing.pdf>, §4.4, (4.10)–(4.14) and the conditional waiting-time calculation following (4.14).
