# Pollaczek–Khinchine formula for the queue length

Consider a work-conserving, first-come first-served M/G/1 queue with unlimited waiting space. Arrivals form a Poisson process of rate $\lambda>0$. The service times are i.i.d. copies of a nonnegative random variable $B$, independent of arrivals, with $0<E[B]<\infty$ and Laplace–Stieltjes transform $\tilde B(s)=E[e^{-sB}]$. Suppose $\rho=\lambda E[B]<1$.

Let $d_n$ be the limiting probability that a departing customer leaves $n$ customers behind. The Pollaczek–Khinchine formula gives the generating function of this distribution:

$$
P_{L^d}(z)=\sum_{n\ge 0}d_n z^n
=\frac{(1-\rho)(1-z)\,\tilde B(\lambda(1-z))}{\tilde B(\lambda(1-z))-z},\qquad |z|<1.
$$

This is also the generating function of the stationary number of customers in the system, including the customer in service, and of the number seen just before an arrival.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [The embedded Markov chain of the M/G/1 queue](the-embedded-markov-chain-of-the-mg1-queue.md)

## Proof depends on

- [Positive recurrence of the M/G/1 departure chain](positive-recurrence-of-the-mg1-departure-chain.md)
- [Poisson arrivals during an independent service time](poisson-arrivals-during-an-independent-service-time.md)
- [Arrivals and departures see the same queue length](arrivals-and-departures-see-the-same-queue-length.md)
- [Poisson arrivals see time averages](../poisson-arrivals-see-time-averages.md)

## Proof sketch

The departure chain has stationary law $(d_n)$ with $d_0=1-\rho$. Let $H(z)$ be the generating function of the number of arrivals during one service. If a departure leaves $i>0$ customers, one of them starts the next service. If it leaves none, the next arrival starts service and is not counted among the arrivals during that service. Conditioning on these two cases in equilibrium and writing $D=P_{L^d}$ gives

$$
zD(z)=H(z)\bigl(D(z)-d_0+zd_0\bigr).
$$

Substituting $H(z)=\tilde B(\lambda(1-z))$ and solving for $D(z)$ gives the displayed transform. Finally, level crossings identify the departure law with the arrival law; Poisson arrivals see time averages, which identifies the arrival law with the time-stationary law.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://www.win.tue.nl/~iadan/queueing.pdf), March 2015, §§7.1–7.2, pp. 61–65: the three sampling laws, the service-arrival probabilities (7.2), the balance equations (7.3), the generating functions (7.4)–(7.5), and the queue-length transform (7.6).
- W. Whitt, [*The M/G/1 Queue*](https://www.columbia.edu/~ww2040/6711F12/lect1101.pdf), November 1, 2012, Theorem 0.1 and equation (4), for the transform in terms of the service-time distribution.
