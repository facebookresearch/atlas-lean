# Which way do Bernoulli shifts factor?

Let $A$ be a nonempty finite discrete alphabet and $p$ a probability law on $A$ with at least two positive masses. Give $A^{\mathbb N}$ and $A^{\mathbb Z}$ their product σ-algebras and iid laws, and let each left shift read coordinate $j+1$ at position $j$. A factor map is measurable, pushes the source law to the target law and intertwines the shifts almost everywhere.

The one-sided shift is ergodic, has Kolmogorov–Sinai entropy $H(p)=-\sum_{p_a>0}p_a\log p_a>0$ in nats, and has itself as a factor by the identity. It has **no** bilateral Bernoulli factor with a measurable event of probability strictly between zero and one. This excludes the bilateral shift with the same letter law and applies to any target product law $q^{\mathbb Z}$ on a measurable alphabet with this nontriviality property.

In the other direction, restriction to nonnegative coordinates is a factor map from $(A^{\mathbb Z},p^{\mathbb Z})$ to $(A^{\mathbb N},p^{\mathbb N})$.

## Expansion

- Invertibility of the bilateral shift for any product law $q^{\mathbb Z}$.
- An event of intermediate probability for the bilateral shift with law $p^{\mathbb Z}$.
- Preservation of product law by restriction to nonnegative coordinates.
- Intertwining of the two shifts by restriction.

## Depends on

- [The one-sided shift](../mixing/shift.md) and [the two-sided shift](../mixing/two-sided-shift.md)
- [Product σ-algebra](../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Measure preservation](../ergodic-theorems-and-averages/measure-preserving-transformations/transporting-a-measure-exactly.md) and [ergodicity](../ergodic-transformations/invariant-sets-modulo-null-sets.md)
- [Kolmogorov–Sinai entropy](../kolmogorov-sinai-entropy/ks-entropy.md)

## Proof depends on

- [Independence and triviality of the Bernoulli future](independence-and-triviality-of-the-bernoulli-future.md): its future tail consists only of the null and conull classes.
- [The obstruction to invertible factors](invertible-factors-in-the-tail.md)
- [Ergodicity of the shift](../mixing/ergodic-shift.md) and [its entropy](../kolmogorov-sinai-entropy/ks-entropy-bernoulli-shift.md)
- [The time-zero entropy rate](../kolmogorov-sinai-entropy/entropy-rel-time-zero.md) and [the one-sided generator theorem](../kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-strong-g.md)
- [Independence of product coordinates](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md) and [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Sources

For $H(p)$, see Paulin's formula (63) in the [future-tail page's sources](invertible-observations-and-the-future-tail.md). The two assertions about factor maps are derived here. The proof is in the commit message.
