# Symmetric queues are quasireversible

A Kelly symmetric queue, such as processor sharing, last-come first-served preemptive resume or an infinite-server station, is quasireversible.

Consider a single-node queue serving customer classes $c \in C$ with independent Poisson arrival streams of rates $\alpha_c > 0$ and class-dependent service-requirement distributions $G_c$ on $(0, \infty)$ having finite positive mean $1/\mu_c = \int_0^\infty x\, dG_c(x) < \infty$. When $n \ge 1$ customers occupy ordered positions $1, \dots, n$:

- Total service effort is supplied at state-dependent rate $\phi(n) > 0$.
- A proportion $\gamma(\ell, n) \ge 0$ of the total service effort is directed to the customer in position $\ell \in \{1, \dots, n\}$, with $\sum_{\ell=1}^n \gamma(\ell, n) = 1$.
- An arriving customer entering a state of $n - 1$ customers is placed into position $\ell \in \{1, \dots, n\}$ with probability $\delta(\ell, n) \ge 0$, with $\sum_{\ell=1}^n \delta(\ell, n) = 1$.

The queue is *symmetric* (Kelly, Section 3.3) if $\gamma(\ell, n) = \delta(\ell, n)$ for every $1 \le \ell \le n$ (examples: processor sharing $\gamma = \delta = 1/n$; LCFS-PR $\gamma(n, n) = \delta(n, n) = 1$; $M/G/\infty$ with $\phi(n) = n$ and $\gamma = \delta = 1/n$).

**Theorem (Kelly, Theorem 3.10).** Let $\rho = \sum_{c \in C} \alpha_c / \mu_c$ and assume the normalization constant

$$
B = \left(\sum_{n=0}^\infty \frac{\rho^n}{\prod_{k=1}^n \phi(k)}\right)^{-1}
$$

is strictly positive. Then a symmetric queue is [quasireversible](quasireversible-queue.md).

## Proof sketch

Represent each service distribution $G_c$ as a countable mixture of finite Erlang (sum-of-exponential) stages. Because $\gamma(\ell, n) = \delta(\ell, n)$, detailed balance between the arrival of a customer into position $\ell$ (entering stage $1$) and the departure of a customer from position $\ell$ (leaving the final stage) holds position-by-position against the time-reversed process where each customer's stage sequence runs in reverse. Kelly's lemma verifies the exact product-form stationary measure over queue length, class vector, and stage vector, whose marginal over queue length depends only on $\rho = \sum_c \alpha_c / \mu_c$ and whose class-$c$ reversed arrival rate equals $\alpha_c$, proving quasireversibility. Weak approximation extends insensitivity from phase-type mixtures to general finite-mean service distributions.

## Remarks

For a single station, the [Poisson occupancy of the M/G/∞ queue](../../../Probability/queueing-theory/infinite-server-and-loss-systems/poisson-occupancy-of-the-mg-infinity-queue.md) and the [insensitivity of the Erlang loss formula](../../../Probability/queueing-theory/infinite-server-and-loss-systems/insensitivity-of-the-erlang-loss-formula.md) are related insensitivity results.

## Depends on

- [Quasireversible Markovian queue](quasireversible-queue.md)

## Proof depends on

- [Rate criterion for quasireversibility](quasireversibility-rate-criterion.md)

## Sources

- F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979 (reprinted Cambridge University Press, 2011, ISBN 978-1-107-40115-0), [http://www.statslab.cam.ac.uk/~frank/BOOKS/kelly_book.html](http://www.statslab.cam.ac.uk/~frank/BOOKS/kelly_book.html), Section 3.3, Theorem 3.10.
