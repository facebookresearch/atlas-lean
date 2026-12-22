# Uniform Poisson approximation of the pseudo-Bayesian drifts

Fix $0<\lambda<e^{-1}$ and $\lambda\le\hat\lambda\le e^{-1}$. Start a slot with backlog $n\in\{0,1,2,\ldots\}$ and real estimate $m\ge1$. Conditional on this state, each backlogged packet attempts independently with probability $1/m$. Write $Y$ for the number of attempts and $A$ for the number of new arrivals, which has Poisson law of mean $\lambda$ conditional on the state. The next backlog is $n+A-\mathbf{1}_{\{Y=1\}}$, and the next estimate is $\max\{1,m+\hat\lambda-1\}$ if $Y\le1$ and $m+\hat\lambda+(e-2)^{-1}$ if $Y\ge2$. Let $c(n,m)$ and $d(n,m)$ be the conditional mean increments of the backlog and estimate, respectively. Set $a=n/m$ and $s=\hat\lambda-\lambda$. Define the limiting signed-error drift for $a\ge0$ by

$$F_s(a)=s-e^{-a}+\frac{1-(1+a)e^{-a}}{e-2}.$$

There is a function $h:(0,\infty)\to[0,\infty)$ with $h(M)\to0$ as $M\to\infty$ such that, for every $M>0$ and every state with $\max\{n,m\}\ge M$,

$$\max\left\{\left|c(n,m)-(\lambda-ae^{-a})\right|,\ \left|d(n,m)-c(n,m)-F_s(a)\right|\right\}\le h(M).$$

Here $ae^{-a}$ is the probability of exactly one attempt under a Poisson law of mean $a$.

## Depends on

- [Idealized slotted multiaccess model](idealized-slotted-multiaccess-model.md)
- [Slotted Aloha backlog transitions and drift](slotted-aloha-backlog-transitions-and-drift.md)
- [Aloha throughput under Poisson attempts](aloha-throughput-under-poisson-attempts.md)

## Proof depends on

- [Exact estimation-error drift in pseudo-Bayesian Aloha](pseudo-bayesian-estimation-error-drift.md)

## Sources

- J. N. Tsitsiklis, "Analysis of a Multiaccess Control Scheme", IEEE Transactions on Automatic Control 32(11) (1987), 1017–1020, author's copy: https://www.mit.edu/~jnt/Papers/J017-87-multiaccess.pdf; Section I, equations (1.1)–(1.2), p. 1017, and Section III, equation (3.3) and Lemma 3.1, p. 1018.
