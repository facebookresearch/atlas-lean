# Supermarket queueing model SQ(d) and mean-field tail ODEs

The supermarket model $\mathrm{SQ}(d)$ extends power-of-$d$-choices load balancing to dynamic arrival-and-departure queues, tracking the fraction of servers with at least $k$ jobs through an infinite system of mean-field differential equations.

Let $n \ge 1$ be the number of parallel FIFO servers, let $\lambda \in (0, 1)$ be the per-server arrival rate, and let $d \ge 1$ be an integer number of choices. In the *supermarket model* $\mathrm{SQ}(d)$:

- Customers arrive as a Poisson process of rate $\lambda n$.
- Each arriving customer chooses $d$ servers independently and uniformly at random (with replacement) and joins the server with the fewest customers currently queued (ties broken uniformly at random).
- Service times are independent exponential random variables of mean $1$ (rate $1$).

At time $t \ge 0$, let $m_i^{(n)}(t)$ be the number of servers holding at least $i$ customers, and define the empirical tail fractions $s_i^{(n)}(t) = m_i^{(n)}(t) / n$ for $i \ge 0$, so $1 = s_0^{(n)}(t) \ge s_1^{(n)}(t) \ge s_2^{(n)}(t) \ge \cdots \ge 0$. The associated deterministic *mean-field ODE system* on sequences $s(t) = (s_0(t), s_1(t), \dots)$ is

$$
\frac{d s_i}{dt} = \lambda\bigl(s_{i-1}^d - s_i^d\bigr) - (s_i - s_{i+1}) \qquad (i \ge 1), \qquad s_0(t) \equiv 1.
$$

Here $\lambda(s_{i-1}^d - s_i^d)$ is the arrival rate into queues of exact length $i - 1$ (all $d$ samples have length $\ge i - 1$ and not all have length $\ge i$), and $s_i - s_{i+1}$ is the departure rate from queues of exact length $i$.

## Depends on

- [Balls into bins with d choices](../balls-into-bins-with-d-choices.md)

## Proof depends on

- [Balls into bins with d choices](../balls-into-bins-with-d-choices.md)

## Sources

- M. Mitzenmacher, "The Power of Two Choices in Randomized Load Balancing", *IEEE Transactions on Parallel and Distributed Systems* 12(10):1094–1104, 2001, [doi:10.1109/71.963420](https://doi.org/10.1109/71.963420), Section 2.1, Equation (1).
- N. D. Vvedenskaya, R. L. Dobrushin and F. I. Karpelevich, "Queueing System with Selection of the Shortest of Two Queues: An Asymptotic Approach", *Problems of Information Transmission* 32(1):15–27, 1996, Section 2.
