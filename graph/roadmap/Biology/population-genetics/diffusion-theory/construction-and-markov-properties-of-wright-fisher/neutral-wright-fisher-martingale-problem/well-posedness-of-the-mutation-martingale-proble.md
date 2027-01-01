# Well-posedness of the Wright–Fisher martingale problem with mutation

Let $\theta_1, \theta_2 \ge 0$ be the scaled mutation rates and write $\theta = \theta_1 + \theta_2$.
For $x \in [0, 1]$ and a real function $f \in C^2[0, 1]$, with one-sided derivatives at the endpoints, set

$$\mathcal{L}_{0, \theta} f(x) = \frac{1}{2} x(1 - x) f''(x) + \frac{1}{2}\bigl(\theta_1 (1 - x) - \theta_2 x\bigr) f'(x).$$

The martingale problem for $(\mathcal{L}_{0, \theta}, C^2[0, 1])$ is well posed.
For every Borel probability measure $\mu$ on $[0, 1]$, there is a continuous $[0, 1]$-valued process
$X = (X_t)_{t \ge 0}$ on a probability space with a filtration $(\mathcal F_t)_{t \ge 0}$ to which $X$ is adapted.
It has initial law $\mu$ and, for every $f \in C^2[0, 1]$, the process

$$M^f_t = f(X_t) - f(X_0) - \int_0^t \mathcal{L}_{0, \theta} f(X_s)\,ds, \qquad t \ge 0,$$

is a martingale for this filtration. All such solutions have the same law on $C([0, \infty), [0, 1])$:
the Markov law with initial distribution $\mu$ and the mutation Feller semigroup $(P^\theta_t)_{t \ge 0}$.

The generator is triangular on polynomials: $\mathcal{L}_{0, \theta} 1 = 0$ and, for every integer $n \ge 1$,

$$\mathcal{L}_{0, \theta}\, x^n = \binom{n}{2}\bigl(x^{n-1} - x^n\bigr) + \frac{n \theta_1}{2}\, x^{n-1} - \frac{n \theta}{2}\, x^n.$$

Remark, not used in the proof: at a regular boundary, as at $0$ when $0 < \theta_1 < 1$, the domain $C^2[0, 1]$ selects the instantaneously reflecting solution.

## Depends on

- [Wright–Fisher generator with two-way mutation](../../wright-fisher-diffusion-with-mutation/mutation-generator.md)
- [Martingale problem for the Wright–Fisher diffusion with selection and two-way mutation](../../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md)
- [Martingale problems](../../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [The Feller semigroup of the Wright–Fisher diffusion with mutation](../wright-fisher-semigroup-and-moment-duality/mutation-wf-feller-semigroup-via-polynomial-dual.md)

## Proof depends on

- [Without selection the generator is the mutation generator](../../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator-zero-left.md)
- [Moment duality for the Wright–Fisher diffusion with two-way mutation](../../wright-fisher-diffusion-with-mutation/moment-duality-with-mutation-killed-absorbed-blo.md)
- [Mutation realization solves the mutation martingale problem](mutation-realization-solves-the-mutation-marting.md)
- [Mutation Wright–Fisher transition kernel and canonical path measure](../construction-of-the-neutral-wright-fisher-diffus/mutation-wf-transition-kernel-and-canonical-path.md)
- [Finite-dimensional kernel of a Markov semigroup at ordered times](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/finite-chain-kernel.md)
- [Dynkin's π–λ theorem](../../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Integrals against a measure composed with a kernel](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/integral-bind.md)
- [Conditional polynomial-semigroup identity for martingale-problem solutions with triangular generators](conditional-polynomial-semigroup-identity-for-ma.md)
- [Moment determinacy on compact subsets of Euclidean space](moment-determinacy-on-compact-subsets-of-r-d-sim.md)
- [Weierstrass approximation theorem on the unit interval](../wright-fisher-semigroup-and-moment-duality/dense-polynomial-functions.md)
- [Conditional polynomial identity implies Markov property and uniqueness in law](conditional-polynomial-identity-implies-markov-p.md)

## Sources

- S. N. Ethier, A class of degenerate diffusion processes occurring in population genetics, *Comm. Pure Appl. Math.* 29 (1976), 483–493, <https://doi.org/10.1002/cpa.3160290503> (well-posedness).
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 10.
- D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Springer (1979) (martingale problems).
