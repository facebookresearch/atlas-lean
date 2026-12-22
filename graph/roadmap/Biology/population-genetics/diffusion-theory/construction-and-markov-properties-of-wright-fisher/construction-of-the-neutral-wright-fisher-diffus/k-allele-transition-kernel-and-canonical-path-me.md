# K-allele transition kernel and canonical path measure on the simplex

Let $K \ge 2$ and let $(T_t)_{t \ge 0}$ be the [neutral $K$-allele Feller semigroup](../wright-fisher-semigroup-and-moment-duality/neutral-k-allele-semigroup-on-the-simplex-via-mu.md) on $C(\Delta_{K-1})$, without mutation or with parent-independent mutation. Then:

1. **Kernels.** For each $t \ge 0$ and $x \in \Delta_{K-1}$ there is a unique Borel probability measure $P_t(x, \cdot)$ on $\Delta_{K-1}$ with $T_t f(x) = \int f\, dP_t(x, \cdot)$ for every $f \in C(\Delta_{K-1})$, given by the Riesz representation of the positive, unit-preserving functional $f \mapsto T_t f(x)$. The map $x \mapsto P_t(x, A)$ is measurable for every Borel set $A$, $P_0(x, \cdot) = \delta_x$, and the kernels satisfy the Chapman–Kolmogorov equations $P_{s+t} = P_s P_t$.
2. **Path measures.** For each $x \in \Delta_{K-1}$, Kolmogorov's extension theorem gives a unique probability measure $P_x$ on the paths $\omega : [0, \infty) \to \Delta_{K-1}$ with the product $\sigma$-algebra, under which the coordinate process is a Markov process with transition kernels $(P_t)$ started at $x$.

## Depends on

- [The simplex of probability vectors on $K$ points](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md)
- [Neutral K-allele semigroup on the simplex via multinomial duality](../wright-fisher-semigroup-and-moment-duality/neutral-k-allele-semigroup-on-the-simplex-via-mu.md)
- [Markov kernels](../../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md)
- [The Riesz measure of a positive continuous linear functional](../../../../../MeasureTheory/integration/compact-riesz-representations/continuous-riesz-measure.md)
- [Path-space measure of a Markov semigroup](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/path-measure.md)

## Proof depends on

- [Compactness of the simplex of probability vectors](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/is-compact-simplex.md)
- [Positive operators on $C(E)$ are given by Markov kernels](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/exists-markov-kernel-of-positive-operato.md)
- [Uniqueness of finite Borel measures with given integrals of bounded continuous functions](../../../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md)
- [Dirac transition measures of the identity operator](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/markov-kernel-of-positive-operator-id-ap.md)
- [Composition law for the kernels of positive unital operators](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/markov-kernel-of-positive-operator-comp.md)
- [Borel measurability of evaluation on the space of probability measures with the weak topology](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/borel-sigma-algebra-of-the-space-of-probability-measures.md)
- [Consistency of the finite-dimensional Markov laws](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/is-projective-measure-family-finite-law.md)
- [Kolmogorov extension theorem](../../../../../Probability/foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)
- [Finite-dimensional marginals of the canonical path measure](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/is-projective-limit-path-measure.md)
- [Markov property and uniqueness of the path law with prescribed finite-dimensional distributions and jointly Borel transitions](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/path-measure-with-an-initial-law.md)
- [Neutral two-allele Wright–Fisher path law](raw-measure.md)
- [Two-allele Wright–Fisher path law with mutation](mutation-wf-transition-kernel-and-canonical-path.md)

## Expansion

A full proof page must still establish:

- joint Borel measurability of $(t,x) \mapsto P_t(x,A)$ for each Borel set $A \subseteq \Delta_{K-1}$;
- determination of the finite-dimensional laws at arbitrary increasing times by the initial state $x$ and the Markov property with kernels $(P_t)$;
- projection consistency: for each $i$, the coordinate $X^i$ under $P_x$ is the two-allele Wright–Fisher process started at $x_i$: neutral when there is no mutation, and with the induced two-type mutation rates under parent-independent mutation.

## Sources

- S. N. Ethier, "A class of degenerate diffusion processes occurring in population genetics", *Communications on Pure and Applied Mathematics* 29(5):483–493, 1976, <https://doi.org/10.1002/cpa.3160290503>
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 10, Section 2, <https://doi.org/10.1002/9780470316658>
