# Contact process self-duality, upper invariant measure, and nontrivial critical rate

The Harris contact process $(\xi_t)$ on $\mathbb{Z}^d$ with infection rate $\lambda > 0$ is self-dual, admits a maximal invariant measure $\bar{\nu}_\lambda$, and exhibits a nontrivial phase transition with $0 < \lambda_c(\mathbb{Z}^d) < \infty$.

Fix $d \ge 1$ and infection rate $\lambda > 0$. In the **contact process** $(\xi_t)_{t \ge 0}$ on $\mathbb{Z}^d$ (viewed as the set $\xi_t \subset \mathbb{Z}^d$ of infected sites), each infected site recovers to healthy at rate $1$, and each healthy site becomes infected at rate $\lambda$ times its number of infected nearest neighbors. Then via time reversal of the Harris graphical representation:

1. **Self-duality:** for all subsets $A, B \subset \mathbb{Z}^d$ and all $t \ge 0$,

    $$
    \mathbb{P}^A\bigl(\xi_t \cap B \ne \emptyset\bigr) = \mathbb{P}^B\bigl(\xi_t \cap A \ne \emptyset\bigr).
    $$

2. **Upper invariant measure and critical threshold:** starting from all sites infected ($A = \mathbb{Z}^d$), the laws of $\xi_t^{\mathbb{Z}^d}$ decrease stochastically as $t \to \infty$ to an extremal invariant measure $\bar{\nu}_\lambda$ satisfying

    $$
    \bar{\nu}_\lambda(0 \in \xi) = \mathbb{P}^{\{0\}}\bigl(\forall t \ge 0,\; \xi_t \ne \emptyset\bigr), \qquad \lambda_c(\mathbb{Z}^d) := \inf\{\lambda > 0 : \bar{\nu}_\lambda \ne \delta_\emptyset\}.
    $$

    The critical rate satisfies $(2d)^{-1} \le \lambda_c(\mathbb{Z}^d) < \infty$ (and by Bezuidenhout–Grimmett, $\bar{\nu}_{\lambda_c} = \delta_\emptyset$).

## Depends on

- [The critical contact process dies out](../../markov-chains/markov-processes-from-transition-semigroups/contact-process/bezuidenhout-grimmett-the-critical-contact-process-dies-out.md)
- [Harris graphical construction of interacting particle systems](harris-graphical-construction-of-ips.md)

## Proof depends on

- [Harris graphical construction of interacting particle systems](harris-graphical-construction-of-ips.md)

## Sources

- T. M. Liggett, *Interacting Particle Systems*, Classics in Mathematics, Springer (2005), [Springer](https://link.springer.com/book/10.1007/b138374), Chapter VI, Section 1, Theorem 1.6 and Theorem 1.33 (pp. 265–276).
- T. M. Liggett, *Stochastic Interacting Systems: Contact, Voter and Exclusion Processes*, Grundlehren der mathematischen Wissenschaften 324, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-03990-8), Chapter I, Section 1, Theorem 1.29.
