# Thinning with a position-dependent retention probability

Let $\tilde\mu$ be a finite measure on a measurable space $E$, let $\rho : E \to [0, 1]$ be measurable, and let $\mu = \rho\,\tilde\mu$ be the measure $\mu(A) = \int_A \rho\, d\tilde\mu$. Let $\tilde T_1, \dots, \tilde T_{\tilde N}$ be the points of a [Poisson point process](poisson-point-process.md) with intensity $\tilde\mu$, and keep each point $\tilde T_i$ independently, given the points, with probability $\rho(\tilde T_i)$.

**Theorem.** The kept points form a Poisson point process with intensity $\mu$: for pairwise disjoint measurable $A_1, \dots, A_m \subseteq E$, the numbers of kept points in $A_1, \dots, A_m$ are independent and Poisson distributed with means $\mu(A_1), \dots, \mu(A_m)$.

**Proof.** If $\tilde\mu(E) = 0$, there are no points almost surely and the conclusion is immediate. Otherwise, realize the process by the mixed binomial construction: $\tilde N$ is Poisson with mean $\tilde\mu(E)$ and, given $\tilde N = n$, the points are independent with law $\tilde\mu / \tilde\mu(E)$. Attach to each point an independent mark $B_i \in \{0, 1\}$ with $\mathbb{P}(B_i = 1 \mid \tilde T_i) = \rho(\tilde T_i)$. Then, given $\tilde N = n$, the pairs $(\tilde T_i, B_i)$ are independent with the law $\nu / \tilde\mu(E)$, where $\nu$ is the finite measure on $E \times \{0, 1\}$ with $\nu(A \times \{1\}) = \mu(A)$ and $\nu(A \times \{0\}) = \tilde\mu(A) - \mu(A)$. So the marked points form the Poisson point process on $E \times \{0, 1\}$ with intensity $\nu$, and its point counts in the disjoint sets $A_k \times \{1\}$ are independent and Poisson with means $\nu(A_k \times \{1\}) = \mu(A_k)$.

This is the *thinning* method of Lewis and Shedler for simulating a nonhomogeneous Poisson process: to sample one with intensity function $\lambda \le \tilde\lambda$ on a region $T \subseteq \mathbb{R}^d$ with $\int_T \tilde\lambda < \infty$, sample the process with the simpler intensity $\tilde\lambda$ (for example a constant bound, by drawing a Poisson number of independent uniform points), and keep each point $t$ with probability $\lambda(t)/\tilde\lambda(t)$, taking this ratio to be $0$ where $\tilde\lambda(t)=0$. It is the analogue of acceptance–rejection sampling for point processes. Constant $\rho \equiv p$, restricted to a bounded window of the line, recovers the [thinning of a Poisson process](../poisson-processes/thinning-2.md) of rate $r$ to rate $pr$.

## Expansion

Statement prerequisites:

- [Poisson point process with finite intensity](poisson-point-process.md)

Proof prerequisites:

- [Mixed binomial process is a Poisson process](map-apply-pi.md), applied on $E \times \{0, 1\}$ to the disjoint sets $A_k \times \{1\}$.
- [Poisson point process with finite intensity](poisson-point-process.md)

## Sources

- G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks, Cambridge University Press, 2017, [authors' version of 21 August 2017](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf): Definition 3.1 (Poisson process), Proposition 3.5 (mixed binomial construction), Definition 5.3 ($K$-marking), Proposition 5.5 and Theorem 5.6 (marking and its intensity), Definition 5.7 ($p$-thinning) and Corollary 5.9 (thinning theorem); §5.3 gives the thinned intensity $p\,\lambda$. Locators refer to the authors' version.
- L. Devroye, *Non-Uniform Random Variate Generation*, Springer-Verlag, New York, 1986, [author's scan of Chapter VI](https://luc.devroye.org/chapter_six.pdf): §1.3, the thinning principle of Lewis and Shedler with a dominating rate function and its comparison with rejection sampling (p. 253), Theorem 1.3 (p. 254) and the thinning algorithm (p. 255).
