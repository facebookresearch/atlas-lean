# Time averages of the stable M/M/s queue-length process

Let $X(t)$ count the customers in service or waiting in an M/M/$s$ queue with an unlimited waiting room. Its continuous-time birth–death chain on $\{0,1,\ldots\}$ jumps from $n$ to $n+1$ at rate $\lambda$ and, for $n\ge 1$, to $n-1$ at rate $\min(n,s)\mu$. Let $s\ge 1$ be an integer, $\mu>0$, $0\le\lambda<s\mu$, and let $\pi$ be the normalized balance distribution. Then $\pi$ is the unique stationary distribution. For every fixed $f:\{0,1,\ldots\}\to\mathbb R$ with $\sum_n\pi_n|f(n)|<\infty$, from every initial state,

$$
\frac{1}{T}\int_0^T f(X(t))\,dt \longrightarrow \sum_{n\ge 0}\pi_n f(n)
\qquad\text{almost surely.}
$$

**Proof.** Exit rates are bounded by $\lambda+s\mu$, so the chain is non-explosive. If $\lambda>0$, all adjacent states communicate. The adjacent balance equations give $\pi Q=0$, so the chain is positive recurrent with stationary law $\pi$. Consider a cycle from entry into state $0$ to the next entry after leaving $0$, including the holding time there. Successive cycles are independent and identically distributed, with finite mean duration $E[C]$. The mean time spent in state $n$ during a cycle is $E[C]\pi_n$. Thus for $f\ge 0$ the expected integral of $f(X(t))$ over a cycle is $E[C]\sum_n\pi_n f(n)$. The renewal-reward theorem gives the limit, since the reward accumulated in an unfinished cycle is bounded by that cycle's full reward. Apply this to the positive and negative parts for signed $f$. Starting elsewhere adds only the interval up to the first visit to $0$, which is almost surely finite.

If $\lambda=0$, irreducibility on the whole state space fails. Starting at $n$, the chain makes exactly $n$ downward jumps in finite time almost surely and stays at $0$. Thus $\pi=\delta_0$ is the unique stationary law and the time average tends to $f(0)$, without a return-cycle argument.

## Depends on

- [Jump-and-holding-time construction of a minimal CTMC](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md)
- [Balance distribution of the M/M/s queue](mms-balance-distribution.md)

## Proof depends on

- [Non-explosion criteria for countable continuous-time chains](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/non-explosion-criteria-and-kolmogorov-equations.md): the bounded exit-rate criterion.
- [Invariant laws and positive recurrence for countable continuous-time chains](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/positive-recurrence-and-invariance-for-countable-ctmcs.md): balance, positive recurrence, and normalized expected occupation during a return cycle.
- [Renewal-reward theorem](../../point-processes/renewal-processes/renewal-reward-theorem.md): converts integrable cycle rewards into almost-sure time averages.

## Sources

- J. Figueroa-O'Farrill, *Mathematics for Informatics 4a*, Lecture 21 (2012), slides 9–11 (M/M/s rates and balance weights).
- J. R. Norris, *Markov Chains*, Cambridge University Press (1997), Theorem 2.7.1 (non-explosion) and §3.5 (invariant distributions and positive recurrence).
- K. Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*, §16.18, “Stationary and Limiting Distributions of Continuous-Time Chains” (return-cycle occupation formula).
- K. Sigman, *Some basic renewal theory: the renewal reward theorem* (2018), §1.2, Theorem 1.2.
