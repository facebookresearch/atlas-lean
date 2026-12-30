# Which way do Bernoulli shifts factor?

Let $A$ be a nonempty finite discrete alphabet and $p$ a probability law on $A$ with at least two positive masses. Give $A^{\mathbb N}$ and $A^{\mathbb Z}$ their product σ-algebras and iid laws, and let each left shift read coordinate $j+1$ at position $j$. A factor map is measurable, pushes the source law to the target law and intertwines the shifts almost everywhere.

The one-sided shift is ergodic, has Kolmogorov–Sinai entropy $H(p)=-\sum_{p_a>0}p_a\log p_a>0$ in nats, and has itself as a factor by the identity. It has **no** bilateral Bernoulli factor with a measurable event of probability strictly between zero and one. This excludes the bilateral shift with the same letter law and applies to any target product law $q^{\mathbb Z}$ on a measurable alphabet with this nontriviality property.

In the other direction, restriction to nonnegative coordinates is a factor map from $(A^{\mathbb Z},p^{\mathbb Z})$ to $(A^{\mathbb N},p^{\mathbb N})$.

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
- [The shift reads the next symbol](../mixing/shift-apply.md): $(\sigma x)_j=x_{j+1}$ on one-sided sequences.
- [The shift preserves the product measure](../mixing/measure-preserving-shift.md): the one-sided shift preserves $p^{\mathbb N}$.
- [Marginal of an infinite product probability measure at a coordinate](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/draw-seq-law-map-eval.md): the coordinate $x_0$ has law $p$ under $p^{\mathbb Z}$.
- [The two-sided left shift](../mixing/two-sided-shift.md): $(\tau x)_n=x_{n+1}$ on bilateral sequences.
- The two-sided shift is a measurable bijection with measurable inverse $x\mapsto(n\mapsto x_{n-1})$ (main, `MathlibExt.Dynamics.Ergodic.BernoulliShift.twoSidedShiftEquiv`) and preserves every product probability law $q^{\mathbb Z}$ on a measurable space (main, `MathlibExt.Dynamics.Ergodic.BernoulliShift.measurePreserving_twoSidedShift`); the inverse of a measure-preserving measurable equivalence preserves measure (Mathlib, `MeasureTheory.MeasurePreserving.symm`).
- Pushing a product probability law forward along reindexing by an injective map gives the product law of the reindexed factors (Mathlib, `MeasureTheory.Measure.map_infinitePi_infinitePi_of_inj`), applied to the injective inclusion of $\mathbb N$ in $\mathbb Z$ (Mathlib, `Int.ofNat_injective`).
- A map into a product space is measurable when each coordinate is (Mathlib, `measurable_pi_iff`); each coordinate is measurable (Mathlib, `measurable_pi_apply`), and the measure of a preimage is that of the pushforward (Mathlib, `MeasureTheory.Measure.map_apply`).
- The logarithm of a number in $(0,1)$ is negative (Mathlib, `Real.log_neg`), and a sum over a nonempty finite set of positive terms is positive (Mathlib, `Finset.sum_pos`).
- The identity map preserves measure (Mathlib, `MeasureTheory.MeasurePreserving.id`).

## Expansion

- Formalize the two factor directions between one-sided and bilateral Bernoulli shifts.

## Sources

For $H(p)$, see Paulin's formula (63) in the [future-tail page's sources](invertible-observations-and-the-future-tail.md). The two assertions about factor maps are derived here. The proof is in the commit message.
