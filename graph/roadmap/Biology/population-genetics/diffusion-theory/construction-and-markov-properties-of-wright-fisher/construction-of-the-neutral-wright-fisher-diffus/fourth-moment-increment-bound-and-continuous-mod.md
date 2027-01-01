# Fourth-moment increment bound and continuous modification for the mutation diffusion

Let $\theta_1, \theta_2 \ge 0$ and let $(P^\theta_t)_{t \ge 0}$ be the transition semigroup of the two-allele Wright–Fisher diffusion with mutation on $[0, 1]$, with generator

$$L_\theta f(y) = \tfrac12 y(1 - y) f''(y) + \tfrac12\bigl(\theta_1(1 - y) - \theta_2 y\bigr) f'(y)$$

on polynomials. For each $x \in [0, 1]$ write $P^\theta_t g(x) = \int g(y)\, P^\theta_t(x, dy)$. Then there is a constant $C_\theta$, depending only on $\theta_1$ and $\theta_2$ and computed from $L_\theta$ applied to the polynomials $y \mapsto (y - x)^4$ and $y \mapsto (y - x)^2$, such that

$$P^\theta_t\bigl((\cdot - x)^4\bigr)(x) \le C_\theta\, t^2 \qquad \text{for all } x \in [0, 1],\ t \in [0, 1].$$

Consequently the coordinate process under the [canonical path measure of the mutation diffusion](mutation-wf-transition-kernel-and-canonical-path.md) started at $x$ satisfies Kolmogorov's continuity condition $\mathbb E_x |X_t - X_s|^4 \le C'_\theta |t - s|^2$ for all $s, t \ge 0$, with $C'_\theta = \max(C_\theta, 1)$, and has a continuous $[0, 1]$-valued modification with $X_0 = x$.

## Depends on

- [Mutation WF transition kernel and canonical path measure](mutation-wf-transition-kernel-and-canonical-path.md)
- [Wright–Fisher generator with two-way mutation](../../wright-fisher-diffusion-with-mutation/mutation-generator.md)
- [Kolmogorov's increment condition with exponents $p = 4$ and $q = 2$](../../../../../Probability/stochastic-calculus/construction-of-brownian-motion/processes-satisfying-the-kolmogorov-increment-co/the-kolmogorov-condition-for-a-process.md)

## Proof depends on

- [Mutation WF Feller semigroup via polynomial duality and chain limits](../wright-fisher-semigroup-and-moment-duality/mutation-wf-feller-semigroup-via-polynomial-dual.md)
- [Kolmogorov continuity condition for the raw Wright–Fisher process](is-kolmogorov-process-raw-process.md), the neutral case
- [Integral identity for a strongly continuous contraction semigroup on the domain of its generator](../../../../../Analysis/operator-theory/integral-identities-for-semigroup-generators.md)
- [Gronwall's inequality in integral form](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Ordered finite-dimensional laws of the Markov path measure](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/map-ordered-path-measure.md)
- [Factorization of a finite Markov law at its last transition](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/map-init-last-finite-chain-law-snoc.md)
- [Kolmogorov's continuous modification theorem for real-valued processes](../../../../../Probability/stochastic-calculus/construction-of-brownian-motion/kolmogorov-continuity-theorem/exists-continuous-modification.md)

## Expansion

A full proof page must still establish:

- the formulas for $L_\theta (y - x)^2$ and $L_\theta (y - x)^4$, with an upper bound on the latter by a constant times $(y - x)^2$ uniform in $x, y \in [0, 1]$;
- the second-moment bound $P^\theta_t((\cdot - x)^2)(x) \le A_\theta t$ for $x, t \in [0, 1]$, with $A_\theta$ and the fourth-moment constant $C_\theta$ explicit in $\theta_1$ and $\theta_2$.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 10, <https://doi.org/10.1002/9780470316658>
