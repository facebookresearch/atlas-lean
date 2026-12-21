# Mutation Wright–Fisher transition kernel and canonical path measure

Let $\theta_1, \theta_2 \ge 0$, $\theta = \theta_1 + \theta_2$, and let $(P^\theta_t)_{t \ge 0}$ be the [Feller semigroup of the two-allele Wright–Fisher diffusion with mutation](../wright-fisher-semigroup-and-moment-duality/mutation-wf-feller-semigroup-via-polynomial-dual.md) on $C([0, 1])$, without selection. Then:

1. **Kernels.** For each $t \ge 0$ and $x \in [0, 1]$ there is a unique Borel probability measure $K^\theta_t(x, \cdot)$ on $[0, 1]$ with $P^\theta_t f(x) = \int f(y)\, K^\theta_t(x, dy)$ for all $f \in C([0, 1])$, by the Riesz representation of the positive, unit-preserving functional $f \mapsto P^\theta_t f(x)$. These kernels are measurable in $x$, satisfy $K^\theta_0(x, \cdot) = \delta_x$ and the Chapman–Kolmogorov equations $K^\theta_{s+t} = K^\theta_s K^\theta_t$, and have mean

    $$\int y\, K^\theta_t(x, dy) = \frac{\theta_1}{\theta} + \Bigl(x - \frac{\theta_1}{\theta}\Bigr) e^{-\theta t/2} \qquad (\theta > 0),$$

    and $\int y\, K^\theta_t(x, dy) = x$ when $\theta = 0$.
2. **Path measures.** For each $x$ there is a unique probability measure $P^\theta_x$ on $[0, 1]^{[0, \infty)}$ with the product $\sigma$-field whose finite-dimensional laws are those of the Markov chain with transitions $(K^\theta_t)$ started at $x$, by Kolmogorov's extension theorem.

## Depends on

- [The Feller semigroup of the Wright–Fisher diffusion with mutation](../wright-fisher-semigroup-and-moment-duality/mutation-wf-feller-semigroup-via-polynomial-dual.md)
- [Wright–Fisher generator with two-way mutation](../../wright-fisher-diffusion-with-mutation/mutation-generator.md)
- [Markov kernel of a positive unital operator](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/markov-kernel-of-positive-operator.md)
- [Markov law at a finite set of times](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/finite-law.md)
- [Path-space measure of a Markov semigroup](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/path-measure.md)

## Proof depends on

- [Positive operators on $C(E)$ are given by Markov kernels](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/exists-markov-kernel-of-positive-operato.md)
- [Finite measures are determined by integrals of bounded continuous functions](../../../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md)
- [Identity operator kernel is pointwise Dirac](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/markov-kernel-of-positive-operator-id-ap.md)
- [Operator composition corresponds to kernel composition](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/markov-kernel-of-positive-operator-comp.md)
- `Real.hasDerivAt_exp`, `Real.exp_zero`, `Real.exp_add`, `Real.exp_pos` and `Real.exp_le_one_iff`
- [Finite Markov laws form a projective family](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/is-projective-measure-family-finite-law.md)
- [Kolmogorov extension theorem](../../../../../Probability/foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)
- [Path measure is the projective limit of the finite Markov laws](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/is-projective-limit-path-measure.md)
- [Uniqueness of a projective limit of finite measures](../../../../../Probability/foundations/kolmogorov-extension-theorem/is-projective-limit-unique.md)

## Expansion

Missing results for the given semigroup: the transition kernel and its composition law, the first moment for both zero and positive total mutation rate, and the unique law on the product $\sigma$-field.

## Sources

- The result is derived here under the stated semigroup hypothesis. The linked semigroup and generator pages specify the assumptions and the mutation-rate convention.
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 10, Sections 1–2, DOI 10.1002/9780470316658 (not read; unverified).
- S. N. Ethier, “A class of degenerate diffusion processes occurring in population genetics”, *Communications on Pure and Applied Mathematics* 29(5):483–493, 1976, DOI 10.1002/cpa.3160290503 (not read; unverified).
