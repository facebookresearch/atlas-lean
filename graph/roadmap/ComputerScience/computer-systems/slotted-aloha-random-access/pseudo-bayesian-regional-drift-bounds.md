# Regional drift bounds for pseudo-Bayesian Aloha

Fix $0<\lambda<e^{-1}$ and $\lambda\le\hat\lambda\le e^{-1}$. Set $s=\hat\lambda-\lambda$ and define $F_s(a)=s-e^{-a}+\frac{1-(1+a)e^{-a}}{e-2}$ for $a\ge0$. Let $\beta\in(0,1]$ be the drift-balance ratio, the unique zero of $F_s$. Start a slot with backlog $n\in\{0,1,2,\ldots\}$ and real estimate $m\ge1$. Conditional on this state, each backlogged packet attempts independently with probability $1/m$. Write $Y$ for the number of attempts and $A$ for the number of new arrivals, which has Poisson law of mean $\lambda$ conditional on the state. The next backlog is $n+A-\mathbf{1}_{\{Y=1\}}$, and the next estimate is $\max\{1,m+\hat\lambda-1\}$ if $Y\le1$ and $m+\hat\lambda+(e-2)^{-1}$ if $Y\ge2$. Let $c(n,m)$ and $d(n,m)$ be the conditional mean increments of the backlog and estimate, respectively. There exist $M>0$, $\delta>0$, and $0<\gamma<\beta/5$ such that every state with $\max\{n,m\}\ge M$ satisfies the following implications, with $a=n/m$:

- If $\beta-5\gamma\le a\le1+5\gamma$, then $c(n,m)\le-\delta$.
- If $a\le\beta-\gamma$, then $d(n,m)-c(n,m)\le-\delta$.
- If $a\ge1+\gamma$, then $d(n,m)-c(n,m)\ge\delta$.

## Depends on

- [Idealized slotted multiaccess model](idealized-slotted-multiaccess-model.md)
- [Slotted Aloha backlog transitions and drift](slotted-aloha-backlog-transitions-and-drift.md)
- [Service exceeds arrivals at the drift-balance ratio](pseudo-bayesian-drift-balance-ratio.md)

## Proof depends on

- [Uniform Poisson approximation of the pseudo-Bayesian drifts](pseudo-bayesian-uniform-drift-limit.md)

## Sources

- J. N. Tsitsiklis, "Analysis of a Multiaccess Control Scheme", IEEE Transactions on Automatic Control 32(11) (1987), 1017–1020, author's copy: https://www.mit.edu/~jnt/Papers/J017-87-multiaccess.pdf; Section I, equations (1.1)–(1.2), p. 1017, and Section III, Lemma 3.3 and its proof, equations (3.4)–(3.6), p. 1019.
