# Product-form theorem for open networks of quasireversible queues

An open network interconnecting quasireversible queues served by customer types following fixed finite route sequences has a stationary distribution equal to the product of the individual nodes' equilibrium distributions evaluated at their route-induced arrival rates.

Consider an open network of $J \ge 1$ queues serving a countable set of customer *types* $i \in I$, where type-$i$ customers arrive externally as independent Poisson processes of rate $\nu_i > 0$, with $\sum_{i \in I} \nu_i < \infty$, and traverse a fixed finite route sequence $r(i, 1), r(i, 2), \dots, r(i, S(i)) \in \{1, \dots, J\}$ before exiting the network (Kelly, Sections 3.1–3.2). Associate to each visit stage $(i, s)$ with $r(i, s) = j$ a customer class at node $j$ whose arrival rate is $\alpha_j(i, s) = \nu_i$.

Assume that when each node $j \in \{1, \dots, J\}$ is considered in isolation driven by independent Poisson arrival streams of rate $\alpha_j(i, s) = \nu_i$ for each route stage $(i, s)$ visiting node $j$, node $j$ is a [quasireversible queue](quasireversible-queue.md) with stationary distribution $\pi_j$ on its state space $\mathcal{S}_j$.

**Theorem (Kelly, Theorem 3.7).** In equilibrium, the joint stationary distribution $\pi$ of the network state $x = (x_1, \dots, x_J) \in \prod_{j=1}^J \mathcal{S}_j$ has the product form

$$
\pi(x_1, \dots, x_J) = \prod_{j=1}^J \pi_j(x_j).
$$

Moreover, at any time $t_0$ in equilibrium, the node states $X_1(t_0), \dots, X_J(t_0)$ are mutually independent, and the final departure streams of customer types exiting the network form independent Poisson processes of rates $\nu_i$.

## Proof sketch

Consider the time-reversed network in which each type-$i$ customer traverses its route in reverse order $r(i, S(i)), \dots, r(i, 1)$ at arrival rate $\nu_i$, with each node $j$ operating under its isolated time-reversed dynamics. Because every isolated node $j$ is quasireversible at the route-induced arrival rates $\alpha_j(i, s) = \nu_i$, customers of class $(i, s)$ arrive at rate $\nu_i$ in every state, both at the node and at its time reversal (Kelly, (3.8) and (3.10)), and the node-level balance equations combine across all $J$ nodes to satisfy Kelly's lemma for the product measure $\pi = \prod_{j=1}^J \pi_j$ against the reversed network generator. Hence $\pi$ is stationary and the exiting streams are independent Poisson processes.

## Remarks

The [Jackson network](../../../Probability/queueing-theory/product-form-networks/stationary-product-form-for-an-open-jackson-network.md) is the case of exponential single-class stations, and [Burke's output theorem](../../../Probability/queueing-theory/markovian-queues/burke-s-output-theorem.md) gives the Poisson departures of a single $M/M/1$ station; the [BCMP stationary product form](../../../Probability/queueing-theory/product-form-networks/bcmp-stationary-product-form.md) treats Markov routing and permits closed chains with fixed populations as well as open ones.

## Depends on

- [Quasireversible Markovian queue](quasireversible-queue.md)

## Proof depends on

- [Quasireversible Markovian queue](quasireversible-queue.md)

## Sources

- F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979 (reprinted Cambridge University Press, 2011, ISBN 978-1-107-40115-0), [http://www.statslab.cam.ac.uk/~frank/BOOKS/kelly_book.html](http://www.statslab.cam.ac.uk/~frank/BOOKS/kelly_book.html), Section 3.1, p. 57 (the routes, with $\sum_i \nu(i)$ finite), and Section 3.2, equations (3.8)–(3.13) and Theorem 3.7, pp. 66–70.
