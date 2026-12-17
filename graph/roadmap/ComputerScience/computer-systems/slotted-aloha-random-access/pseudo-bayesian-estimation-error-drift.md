# Exact estimation-error drift in pseudo-Bayesian Aloha

Start a slot with $n\in\{0,1,2,\ldots\}$ backlogged packets and a real estimate $m\ge 1$. Conditional on this state, each backlogged packet attempts independently with probability $1/m$. Write $Y$ for the number of attempts and $A$ for the number of new arrivals during the slot, which has Poisson law with mean $\lambda>0$ conditional on the starting state. The next backlog is $N'=n+A-\mathbf{1}_{\{Y=1\}}$. For a fixed $\hat\lambda>0$, the next estimate is $\hat N'=\max\{1,m+\hat\lambda-1\}$ if $Y\le1$ and $\hat N'=m+\hat\lambda+(e-2)^{-1}$ if $Y\ge2$.

Put $q=1-1/m$, $p_0=q^n$, and $p_1=nq^{n-1}/m$ for $n\ge1$, with $p_1=0$ for $n=0$ and $0^0=1$. Write $p_2=1-p_0-p_1$ for the collision probability. Let $c(n,m)$ and $d(n,m)$ be the conditional means of $N'-n$ and $\hat N'-m$, respectively, given the starting state. Then $c(n,m)=\lambda-p_1$, and the conditional mean of the signed-error increment $(\hat N'-N')-(m-n)$ is

$$d(n,m)-c(n,m)=\hat\lambda-\lambda-p_0+\frac{p_2}{e-2}+\max\{0,2-m-\hat\lambda\}(p_0+p_1).$$

## Depends on

- [Idealized slotted multiaccess model](idealized-slotted-multiaccess-model.md)
- [Slotted Aloha backlog transitions and drift](slotted-aloha-backlog-transitions-and-drift.md)

## Proof depends on

None.

## Sources

- J. N. Tsitsiklis, "Analysis of a Multiaccess Control Scheme", IEEE Transactions on Automatic Control 32(11) (1987), 1017–1020, author's copy: https://www.mit.edu/~jnt/Papers/J017-87-multiaccess.pdf; Section I, equations (1.1)–(1.2), p. 1017, and Section III, drift calculation (3.1)–(3.2), p. 1018.
