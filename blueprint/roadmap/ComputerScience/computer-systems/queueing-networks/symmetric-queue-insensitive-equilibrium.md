# Insensitive equilibrium law of a symmetric queue

In equilibrium, the number of customers in a Kelly symmetric queue has a law that depends on the service-requirement distributions only through their means.

Consider a single-node queue serving customer classes $c \in C$ with independent Poisson arrival streams of rates $\alpha_c > 0$ and class-dependent service-requirement distributions $G_c$ on $(0, \infty)$ having finite positive mean $1/\mu_c = \int_0^\infty x\, dG_c(x) < \infty$. When $n \ge 1$ customers occupy ordered positions $1, \dots, n$:

- Total service effort is supplied at state-dependent rate $\phi(n) > 0$.
- A proportion $\gamma(\ell, n) \ge 0$ of the total service effort is directed to the customer in position $\ell \in \{1, \dots, n\}$, with $\sum_{\ell=1}^n \gamma(\ell, n) = 1$.
- An arriving customer entering a state of $n - 1$ customers is placed into position $\ell \in \{1, \dots, n\}$ with probability $\delta(\ell, n) \ge 0$, with $\sum_{\ell=1}^n \delta(\ell, n) = 1$.

The queue is *symmetric* (Kelly, Section 3.3) if $\gamma(\ell, n) = \delta(\ell, n)$ for every $1 \le \ell \le n$ (examples: processor sharing $\gamma = \delta = 1/n$; LCFS-PR $\gamma(n, n) = \delta(n, n) = 1$; $M/G/\infty$ with $\phi(n) = n$ and $\gamma = \delta = 1/n$).

**Theorem (Kelly, Theorem 3.10).** Let $\rho = \sum_{c \in C} \alpha_c / \mu_c$ and assume the normalization constant

$$
B = \left(\sum_{n=0}^\infty \frac{\rho^n}{\prod_{k=1}^n \phi(k)}\right)^{-1}
$$

is strictly positive. Then, in equilibrium, the probability of observing $n$ customers in the queue is

$$
\pi(n) = B \frac{\rho^n}{\prod_{k=1}^n \phi(k)},
$$

which is *insensitive* to the shapes of the service-requirement distributions $G_c$ beyond their means $1/\mu_c$; conditioned on $n$, the classes of the $n$ customers are independent with class-$c$ probability $(\alpha_c / \mu_c) / \rho$, and the amounts of *service already received* by the $n$ customers are mutually independent with densities $\mu_c (1 - G_c(x))$ (the equilibrium age distributions of $G_c$).

## Proof sketch

The product-form stationary measure over queue length, class vector and service stage vector found for [quasireversibility](symmetric-queue-insensitivity.md) has a queue-length marginal that depends only on $\rho$, and conditioning on $n$ gives the class and attained-service laws. Weak approximation by mixtures of Erlang distributions extends the law to general finite-mean service distributions.

## Depends on

- [Symmetric queues are quasireversible](symmetric-queue-insensitivity.md)

## Proof depends on

- [Symmetric queues are quasireversible](symmetric-queue-insensitivity.md)

## Sources

- F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979 (reprinted Cambridge University Press, 2011, ISBN 978-1-107-40115-0), [http://www.statslab.cam.ac.uk/~frank/BOOKS/kelly_book.html](http://www.statslab.cam.ac.uk/~frank/BOOKS/kelly_book.html), Section 3.3, Theorem 3.10.
