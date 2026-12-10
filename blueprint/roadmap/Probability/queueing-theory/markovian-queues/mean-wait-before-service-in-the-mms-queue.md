# Mean wait before service in the M/M/s queue

Consider the first-come, first-served M/M/$s$ queue with an unlimited waiting room, $s\ge 1$ servers, Poisson arrivals of rate $0<\lambda<s\mu$, and independent exponential service times of rate $\mu>0$, independent of the arrivals. Let $W$ be the wait from arrival until service starts for a typical arriving customer in steady state, counting an immediate start as zero. Write $L_q$ for the number waiting at a stationary time and $\Pi_W$ for the Erlang-C delay probability. Then

$$
E[W]=\frac{E_\pi[L_q]}{\lambda}=\frac{\Pi_W}{s\mu-\lambda}.
$$

To see why the customer average exists, consider cycles between successive returns to the empty queue after leaving it. In a complete cycle the sum of all customers' waits equals the area under the number-waiting path: each customer contributes just the interval from arrival to service entry. By the return-cycle occupation formula this area has finite mean $E[C]E_\pi[L_q]$, where $C$ is the cycle duration. Credit each customer's whole wait at arrival. The reward credited in an unfinished cycle is bounded by that cycle's total wait, so renewal reward gives an almost-sure limit for the sum of waits per unit time. The arrival count per unit time tends to $\lambda>0$; division therefore gives a finite long-run mean per customer. This is the steady-state arrival mean: a cycle contributes once for each of its arrivals, not once for each unit of time.

Little's law applied to the waiting line now gives $\lambda E[W]=E_\pi[L_q]$, since the time average of the number waiting is its stationary mean. Substituting $E_\pi[L_q]=\Pi_W\rho/(1-\rho)$ with $\rho=\lambda/(s\mu)$ yields the formula. At $\lambda=0$ there is no customer mean and Little's law cannot be divided by the arrival rate.

## Depends on

- [All servers busy and mean number waiting in the stationary M/M/s queue](stationary-busy-probability-and-mean-queue-length.md): the stationary mean $E_\pi[L_q]$.
- [Erlang-C probability that an arriving customer waits](erlang-c-arrival-delay-probability.md): the interpretation of $\Pi_W$ for customers.

## Proof depends on

- [Time averages of the stable M/M/s queue-length process](time-averages-of-the-mms-queue-length-process.md): apply the occupation formula to the integrable, unbounded function $n\mapsto\max(n-s,0)$.
- [Area under the number-in-system path](../littles-law/area-under-number-in-system.md): the sum of waiting intervals over a complete cycle.
- [Renewal-reward theorem](../../point-processes/renewal-processes/renewal-reward-theorem.md): existence of the long-run reward rate for customer waits.
- [Elementary renewal theorem](../../point-processes/renewal-processes/elementary-renewal-theorem.md): the arrival count divided by elapsed time tends to $\lambda$ for exponential interarrival times of mean $1/\lambda$.
- [Little's law](../littles-law/littles-law.md): relates the customer and time averages, taking service entry as departure from the waiting line.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://www.win.tue.nl/~iadan/queueing.pdf), Eindhoven University of Technology lecture notes, §5.2, formulas (5.2)–(5.3).
- K. Sigman, *Notes on Little's Law* (2009), §1.1, Theorem 1.1 and equations (7)–(12); *Some basic renewal theory: the renewal reward theorem* (2018), §§1.1–1.2, Theorems 1.1–1.2.
