# Stationary waiting-time tail in an M/M/c queue

Consider a stationary first-come first-served M/M/$c$ queue. Arrivals are Poisson at rate $\lambda>0$, and the $c$ identical servers have independent exponential service times of rate $\mu>0$, independent of arrivals. Put $a=\lambda/\mu$ and $\rho=a/c<1$. Let $W$ be the time from a stationary arrival until service begins, not including service, and let $C(c,a)$ be the Erlang-C delay probability. Then

$$
\mathbb P(W>t)=C(c,a)e^{-(c\mu-\lambda)t},\qquad t\ge0.
$$

The mass at zero is $1-C(c,a)$. Conditional on a positive wait, $W$ is exponential of rate $c\mu-\lambda$. In particular $\mathbb E W=C(c,a)/(c\mu-\lambda)$.

If $\lambda=0$ and $c\ge1$, the stationary system is empty; a virtual customer would wait zero, but there is no waiting-time distribution sampled from actual customer arrivals.

## Depends on

- [The Erlang-C delay probability and the mean wait in the M/M/s queue](erlang-c-delay-probability-and-mean-wait.md): the delay probability $C(c,a)$.

## Proof depends on

- [Balance distribution of the M/M/s queue](mms-balance-distribution.md): existence and uniqueness of normalized cut-balance weights and their geometric tail $\pi_{c+n}=\pi_c\rho^n$.

## Proof

The queue length has birth rate $\lambda$ and death rate $\min(n,c)\mu$ in state $n$. The corresponding rates are bounded by $\lambda+c\mu$, so Poisson ticks of that rate, with a transition to each neighbor with probability equal to its rate divided by the tick rate and a hold otherwise, represent the queue-length chain. Detailed balance preserves $\pi$ at each tick and hence in continuous time. Conversely, in any stationary law, equilibrium of flow across the cut $\{0,\ldots,n\}$ gives the adjacent-state balance equation, since the only transitions across it are between $n$ and $n+1$. The normalized balance weights are unique, so any stationary law has queue-length distribution $\pi$.

The law of the stationary tagged arrival here is the Palm law: the probability of a property of a customer and its wait is the expected number of arrivals with that property in a stationary unit interval divided by $\lambda$. For the queue-length chain, select the transitions $j\to j+1$, i.e. the arrivals. Their rate is $\lambda$ in every state. The stationary PASTA theorem for constant-rate selected transitions (Le Boudec, Theorem 7.13) identifies the queue length just before the tagged arrival with the law $\pi$; this is the arrival-seen law used in Adan and Resing, §5.1. The pathwise long-run PASTA theorem is related but does not by itself make this identification.

An arrival seeing fewer than $c$ customers begins service immediately. If it sees $c+n$ customers with $n\ge0$, exactly $n+1$ completions are needed before it begins service. Arrivals behind the tagged customer do not affect this count. While it waits, all servers are busy. At each completion up to its service start, memorylessness and the new independent service time (if another waiting customer enters service) give the next intercompletion time an exponential law of rate $c\mu$, independently of the previous intervals. Thus conditional on seeing $c+n$ the wait has the law of the time of the $(n+1)$-st point of a rate-$c\mu$ Poisson process. This only describes completions up to the start of service, not departures from the whole queue.

Let $K_t$ count the points of that comparison process in $[0,t]$. The event of waiting beyond $t$, conditional on seeing $c+n$, has probability $\mathbb P(K_t\le n)$. Summing over the observed queue length and interchanging two nonnegative sums gives

$$
\begin{aligned}
\mathbb P(W>t)
 &=\sum_{n\ge0}\pi_c\rho^n\mathbb P(K_t\le n)\\
 &=\frac{\pi_c}{1-\rho}\sum_{k\ge0}\rho^k e^{-c\mu t}\frac{(c\mu t)^k}{k!}\\
 &=C(c,a)e^{-c\mu(1-\rho)t}.
\end{aligned}
$$

Here $\pi_c/(1-\rho)=C(c,a)$, and $c\mu(1-\rho)=c\mu-\lambda>0$. Setting $t=0$ gives the positive-wait probability. Dividing by that probability gives the conditional tail, and integrating the unconditional tail gives the mean. At zero arrival rate the balance law is concentrated at zero, giving the separate virtual-customer case.

## Expansion

A sound expansion specifies the following prerequisites and links their statements.

- Construct the queue-length chain from the arrival and service processes and identify its unique stationary law from the cut-balance equations.
- State stationary (Palm) PASTA for the queue-length process: for each state $j$, the expected number of arrivals in a unit interval that see $j$ just before joining equals $\lambda\pi_j$. Keep this distinct from the [long-run sample-path averages](../poisson-arrivals-see-time-averages.md).

## Sources

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology, March 26, 2015 edition, <https://www.win.tue.nl/~iadan/queueing.pdf>, §5.1, pp. 43–44, and (5.1) for the cut equations, stationary arrival-seen weights and delay probability; §5.3, p. 46, derives the waiting-time tail and the conditional exponential law by the same intercompletion-time calculation.
- J.-Y. Le Boudec, *Performance Evaluation of Computer and Communication Systems*, author’s version 2.3.2, July 26, 2026, <https://leboudec.github.io/perfeval/book/perf.pdf>, §7.2.2 and (7.22) for event-sampled Palm probability, and §7.5.1–2, Theorems 7.12(4) and 7.13, for the stationary law seen just before constant-rate selected transitions.
