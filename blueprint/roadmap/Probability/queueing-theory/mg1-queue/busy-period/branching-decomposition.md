# Branching decomposition at the first service

Consider a first-come, first-served M/G/1 queue with Poisson arrivals of rate $\lambda>0$ and one work-conserving server. The service times are i.i.d., nonnegative, and independent of the arrivals, with common mean $m>0$ and $\lambda m<1$. Let $P$ be the length of the busy period started by an arrival to an empty queue. Let $B$ be the first customer's service time, and $N(B)$ the number of further arrivals during this service. Conditional on $B=t$, this count has the Poisson law with mean $\lambda t$.

Take independent copies $P_1,P_2,\ldots$ of $P$, independent of the pair $(B,N(B))$. Then

$$
P \stackrel{d}{=} B+\sum_{k=1}^{N(B)}P_k,
$$

where the sum is zero if nobody arrives during the first service. The count need not be independent of $B$.

## Proof idea

Label the arrivals during the first service in order. After the first customer leaves, serve the first labeled customer and all arrivals generated during that family's services before turning to the next label. This work-conserving order leaves the end of the original busy period unchanged. The switch to the next family occurs at a random time. The proof uses Poisson regeneration there, together with the independence of the unused service requirements, to give the next family's duration the law of a one-customer busy period independently of the earlier families.

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)
- [Poisson arrivals during an independent service time](../poisson-arrivals-during-an-independent-service-time.md)

## Proof depends on

- [The workload does not depend on the service order](../the-workload-does-not-depend-on-the-service-order.md)

## Expansion

The missing prerequisite is the strong Markov property for the Poisson arrival process $N$ at service and family completions. Let $\mathcal F_t$ be the arrival history through $t$, enlarged by the independent sequence of service requirements. For an almost surely finite stopping time $T$ of this filtration, show that $(N(T+u)-N(T))_{u\ge 0}$ is independent of $\mathcal F_T$ and has the law of a rate-$\lambda$ Poisson process. Apply this at the end of the first service and then at each family completion.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, §7.9, p. 73, relation (7.19) and the conditioning argument below it.
- J. Abate and W. Whitt, [“Solving probability transform functional equations for numerical inversion”](https://www.columbia.edu/~ww2040/solve.pdf), *Operations Research Letters* (1992), §2, equations (2.2)–(2.3), for the independent-copy formulation.
