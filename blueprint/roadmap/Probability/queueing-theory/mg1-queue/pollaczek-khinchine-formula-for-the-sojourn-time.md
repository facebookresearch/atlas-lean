# Pollaczek–Khinchine formula for the sojourn time

In the M/G/1 queue customers arrive according to a Poisson process of rate $\lambda > 0$ and are served one at a time, first come first served, by a single server; the service times are i.i.d. copies of a nonnegative random variable $B$ with $E[B] > 0$, independent of the arrival process, with Laplace–Stieltjes transform $\tilde B(s) = E[e^{-sB}]$, and the occupation rate is $\rho = \lambda E[B] < 1$. The sojourn time $S$ of a customer arriving in the stationary regime, the time from its arrival to its departure, has Laplace–Stieltjes transform

$$
\tilde S(s) = E[e^{-sS}] = \frac{(1 - \rho)\,\tilde B(s)\, s}{\lambda \tilde B(s) + s - \lambda}, \qquad s > 0 .
$$

Under first-come first-served service, the customers a departing customer leaves behind are exactly those that arrived during its sojourn. Thus the generating function of the departure queue length is $\tilde S(\lambda - \lambda z)$; the formula follows from the [Pollaczek–Khinchine formula for the queue length](pollaczek-khinchine-queue-length-transform.md) by the substitution $s = \lambda - \lambda z$. For exponential service times with rate $\mu$, $S$ is exponential with rate $\mu(1 - \rho)$.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Pollaczek–Khinchine formula for the queue length](pollaczek-khinchine-queue-length-transform.md)

## Proof depends on

- [Poisson arrivals during an independent service time](poisson-arrivals-during-an-independent-service-time.md)

## Expansion

**Identify the departure count from a stationary arrival.** Condition on the system just before the tagged arrival and on its own service requirement. With first-come first-served service, this information determines its sojourn $S$; later arrivals cannot delay it. The future Poisson increments at the typical stationary arrival are independent of this information. Conditional on $S=t$, the number of later arrivals during the sojourn is therefore Poisson with mean $\lambda t$. This is a mixture against the law of $S$, without a density assumption, and gives a count of zero when $S=0$. Under the departure chain's ordering of customers, the later arrivals are precisely the customers left behind by the tagged departure. If services of length zero lead to simultaneous completions, count departures in customer order, not after all departures at the same clock time. A future arrival at the sojourn endpoint has probability zero conditional on the tagged sojourn.

**Extend the identity before dividing.** For real $z\in[0,1)$ the conditional Poisson generating function gives $P_{L^d}(z)=\tilde S(\lambda(1-z))$. Substitution in the linked queue-length formula initially gives only $0<s=\lambda(1-z)\le\lambda$. Put $D(s)=s-\lambda+\lambda\tilde B(s)$ and cross-multiply on that interval:

$$
D(s)\,\tilde S(s)=(1-\rho)s\,\tilde B(s).
$$

The remaining proof step is to establish the holomorphy of both Laplace transforms on $\operatorname{Re}s>0$. On each compact subset of this half-plane the real part is bounded below by a positive $a$, and $x^k e^{-a x}$ is bounded for $x\ge0$ and each nonnegative integer $k$. This gives the domination needed for differentiation of transforms of the finite probability laws. Apply the identity theorem to the cross-multiplied identity on the connected half-plane, using the real interval of agreement. For real $s>0$, the inequality $1-e^{-sB}\le sB$ gives $D(s)\ge s(1-\rho)>0$, so division there gives the stated formula. This argument does not require the denominator to be nonzero at complex arguments. At zero, use continuity of the transform and its normalization $\tilde S(0)=1$, not division by $D(0)$.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), Eindhoven University of Technology lecture notes, March 26, 2015 version, §7.3, printed pp. 66–67, formula (7.7) and Example 7.3.1. The notes identify the FCFS departure count, derive the transform by substitution, and give the exponential-service example. Their displayed mixture uses a density; conditioning against the law of $S$ and extending the cross-multiplied identity are the proof steps outlined here.
