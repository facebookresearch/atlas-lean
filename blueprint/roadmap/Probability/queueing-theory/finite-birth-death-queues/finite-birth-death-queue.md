# Finite-capacity and finite-source single-server queue models

These are two single-server queues whose number-in-system process is a finite continuous-time Markov chain. In the first, a system of total capacity $K$, including the job in service, turns away arrivals when full. In the second, $N$ machines break down and wait for one repairer.

## Common setting

Fix real rates $\lambda>0$ and $\mu>0$. Each model below is a continuous-time Markov chain $(X(t))_{t\ge 0}$ on a finite state space $S$. It has an arbitrary initial distribution on $S$ and the rate matrix $Q=(q(m,n))_{m,n\in S}$ given explicitly. Every off-diagonal entry not listed is $0$. Each diagonal entry is minus the sum of the off-diagonal entries in its row, so $Q$ is a [rate matrix](../../markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md). This page does not define general birth-death chains. It only specifies these two rate matrices and how their rates are read.

## Model 1: single server with total capacity $K$ (the M/M/1/K queue)

**Data.**

- An integer $K\ge 1$, the total capacity. This counts the job in service.
- Arrival attempts form a Poisson process of rate $\lambda$.
- Service times are independent and exponential with rate $\mu$.
- The attempts and the service times are independent of each other.

$X(t)\in S=\{0,1,\dots,K\}$ is the number of jobs present, counting the one in service. An attempt that finds $X(t^-)<K$ is admitted. An attempt that finds $X(t^-)=K$ is lost: it leaves immediately, does not change the state, and never returns. The server works whenever $X(t)\ge 1$ and idles when $X(t)=0$.

**Rate matrix.**

$$
q(n,n+1)=\lambda \quad (0\le n\le K-1),\qquad q(n,n-1)=\mu \quad (1\le n\le K),
$$

$$
q(n,n)=-\bigl(\lambda\,\mathbf 1\{n\le K-1\}+\mu\,\mathbf 1\{n\ge 1\}\bigr)\quad (0\le n\le K).
$$

**Boundary transitions.**

- In state $0$ the only transition is $0\to 1$, at rate $\lambda$. There is no service, so no downward move.
- In state $K$ the only transition is $K\to K-1$, at rate $\mu$. Attempts still occur at rate $\lambda$, but all of them are lost and none moves the chain.
- When $K=1$, $S=\{0,1\}$, with $q(0,1)=\lambda$ and $q(1,0)=\mu$. This is the single-server loss system: there is no waiting room.

**Rates to keep distinct.**

- The *arrival-attempt rate* is $\lambda$ in every state.
- The *admitted-arrival rate* in state $n$ is $\lambda\,\mathbf 1\{n\le K-1\}$. This is the rate that appears in $Q$.
- The *loss rate* in state $n$ is $\lambda\,\mathbf 1\{n=K\}$.
- The *service-completion rate* in state $n$ is $\mu\,\mathbf 1\{n\ge 1\}$.

In equilibrium, averaging these rates against the stationary distribution gives the corresponding throughputs. They are results about this model, not part of the definition.

## Model 2: $N$ machines and one repairer (the finite-source M/M/1//N queue)

**Data.**

- An integer $N\ge 1$, the number of machines.
- Each machine that is up runs an exponential failure clock of rate $\lambda$.
- A machine that fails joins the repair queue.
- A single repairer works on one failed machine at a time. Repair times are exponential with rate $\mu$.
- A repaired machine is up again immediately, and its failure clock restarts.
- All failure clocks and repair times are mutually independent.

$X(t)\in S=\{0,1,\dots,N\}$ is the number of machines down, counting the one in repair. So $N-X(t)$ machines are up. The repairer works whenever at least one machine is down; take the queue to be first come, first served.

**Rate matrix.**

$$
q(n,n+1)=(N-n)\lambda \quad (0\le n\le N-1),\qquad q(n,n-1)=\mu \quad (1\le n\le N),
$$

$$
q(n,n)=-\bigl((N-n)\lambda+\mu\,\mathbf 1\{n\ge 1\}\bigr)\quad (0\le n\le N).
$$

The upward rate holds because the minimum of $N-n$ independent exponential clocks of rate $\lambda$ is exponential with rate $(N-n)\lambda$. Memorylessness lets the clocks of machines that are still up be treated as restarted at every transition.

**Boundary transitions.**

- In state $0$ every machine is up. The only transition is $0\to 1$, at rate $N\lambda$, and the repairer is idle.
- In state $N$ no machine is up, so the failure rate $(N-N)\lambda$ is $0$. The only transition is $N\to N-1$, at rate $\mu$.
- No failure is ever lost. The source is finite, and failures stop when it is exhausted.

**Rates to keep distinct.**

- The *per-machine failure rate* is $\lambda$, and it applies to up machines only.
- The *total failure (arrival) rate* in state $n$ is $(N-n)\lambda$. It depends on the state and is not a Poisson rate.
- The *repair-completion rate* in state $n$ is $\mu\,\mathbf 1\{n\ge 1\}$.

## Remarks

- Both chains are irreducible on $S$. Every upward rate with $n<\max S$ is positive, and every downward rate with $n\ge 1$ is positive. This uses $\lambda>0$, $\mu>0$, and, in Model 2, $N-n\ge 1$ for $n\le N-1$.
- No ratio such as $\lambda/\mu$ enters the definition. Where later results use $\rho=\lambda/\mu$, the denominator is nonzero because $\mu>0$.
- The two models differ only in the upward rate. Model 1 has the constant rate $\lambda$, cut to $0$ by capacity at $n=K$. Model 2 has the rate $(N-n)\lambda$, which falls linearly to $0$ at $n=N$.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md): the external clock counts every attempted arrival, including an attempt rejected at capacity.
- [Rate matrix](../../markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)

## Proof depends on

None.

## Sources

- R. C. Larson and A. R. Odoni, [*Urban Operations Research*, §4.6.3, “One Operator, Finite Number of Lines”](https://web.mit.edu/urban_or_book/www/book/chapter4/4.6.3.html), figure 4.8: the state is the number in the system, including the customer being served; attempts at capacity are lost without a retry.
- I. Glaropoulos, [*M/M/m systems with limited number of customers*, exercise 6.6 and figure 1, pp. 1–2](https://www.kth.se/social/upload/50a97814f2765402310e8640/chapter8.pdf#page=1), KTH, 2012. The state counts **working** machines. With $N$ machines and $n$ down, its index is $i=N-n$: failure rate $i\lambda$ and one repair at rate $\mu$ while $n>0$.
