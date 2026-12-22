# Kelly multiclass product-form theorem for route-based queueing networks

In an open Kelly network of FIFO exponential nodes and general-service symmetric nodes serving multiple customer types along deterministic route sequences, the equilibrium joint distribution of customer types and positions factorizes across nodes.

Consider an open network of $J \ge 1$ queues where each queue $j$ is either a [symmetric queue](symmetric-queue-insensitivity.md) (with general finite-mean class-specific service distributions) or a first-come first-served queue with state-dependent service rate $\phi_j(n_j) > 0$ and identical exponential service requirements of mean $1/\mu_j$ for all visiting customers. There is a countable set of customer *types* $i \in I$; type-$i$ customers arrive externally as independent Poisson processes of rate $\nu_i > 0$, with $\sum_{i \in I} \nu_i < \infty$, and follow a finite route sequence $r(i, 1), r(i, 2), \dots, r(i, S(i)) \in \{1, \dots, J\}$ before exiting the network.

At node $j$, let $a_j(i, s) = \nu_i / \mu_{i,s}$ whenever $r(i, s) = j$ (where $1 / \mu_{i,s} > 0$ is the mean service requirement of type $i$ at stage $s$, equal to $1/\mu_j$ at a FIFO exponential node), and define the total offered load at node $j$ as

$$
a_j = \sum_{i \in I} \sum_{s : r(i, s) = j} a_j(i, s).
$$

**Theorem (Kelly, Section 3.1, Theorem 3.1; combined with Theorems 3.7 and 3.10).** If at every node $j \in \{1, \dots, J\}$ the normalization constant

$$
B_j = \left(\sum_{n=0}^\infty \frac{a_j^n}{\prod_{k=1}^n \phi_j(k)}\right)^{-1}
$$

is strictly positive, then the network has a unique product-form stationary distribution:

$$
\pi(c_1, \dots, c_J) = \prod_{j=1}^J \pi_j(c_j),
$$

where $c_j = \bigl((i_1, s_1), \dots, (i_{n_j}, s_{n_j})\bigr)$ lists the ordered type-and-stage labels at node $j$, and

$$
\pi_j(c_j) = B_j \frac{\prod_{\ell=1}^{n_j} a_j(i_\ell, s_\ell)}{\prod_{k=1}^{n_j} \phi_j(k)}.
$$

In particular, the queue lengths $n_1, \dots, n_J$ are independent in equilibrium with $\mathbb{P}(n_j = n) = B_j a_j^n / \prod_{k=1}^n \phi_j(k)$.

## Proof sketch

Each route stage $(i, s)$ visiting node $j$ enters node $j$ at rate $\alpha_j(i, s) = \nu_i$. Every FIFO node with identical exponential service requirements of mean $1/\mu_j$ and every [symmetric queue](symmetric-queue-insensitivity.md) with general finite-mean service distributions is quasireversible at these arrival rates with isolated stationary distribution $\pi_j(c_j)$ (Kelly, Theorem 3.1 and Corollary 3.3 with the remark on p. 67 for the first, Theorem 3.10 for the second). Applying [Kelly's product-form theorem for open networks of quasireversible queues](kelly-network-of-quasireversible-queues.md) (Theorem 3.7) immediately yields the joint product-form stationary law $\pi = \prod_{j=1}^J \pi_j$.

## Depends on

- [Product-form theorem for open networks of quasireversible queues](kelly-network-of-quasireversible-queues.md)
- [Symmetric queues are quasireversible](symmetric-queue-insensitivity.md)
- [Insensitive equilibrium law of a symmetric queue](symmetric-queue-insensitive-equilibrium.md)

## Proof depends on

- [Product-form theorem for open networks of quasireversible queues](kelly-network-of-quasireversible-queues.md)
- [Symmetric queues are quasireversible](symmetric-queue-insensitivity.md)
- [Insensitive equilibrium law of a symmetric queue](symmetric-queue-insensitive-equilibrium.md)

## Sources

- F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979 (reprinted Cambridge University Press, 2011, ISBN 978-1-107-40115-0), [http://www.statslab.cam.ac.uk/~frank/BOOKS/kelly_book.html](http://www.statslab.cam.ac.uk/~frank/BOOKS/kelly_book.html), Section 3.1 (the routes, with $\sum_i \nu(i)$ finite, p. 57; Theorem 3.1 and Corollaries 3.3 and 3.4, pp. 61–63), Section 3.2 (the remark on p. 67 that a queue of Section 3.1 is quasireversible; Theorem 3.7, p. 70), and Section 3.3 (Theorem 3.10, p. 78). The source proves the symmetric-queue results for service requirements that are mixtures of gamma distributions (Theorem 3.8) and gives only an outline of proof for arbitrary distributions (Theorem 3.10).
- F. P. Kelly, "Networks of Queues", *Advances in Applied Probability* 8(2):416–432, 1976, [doi:10.2307/1425912](https://doi.org/10.2307/1425912), Theorem 1.
