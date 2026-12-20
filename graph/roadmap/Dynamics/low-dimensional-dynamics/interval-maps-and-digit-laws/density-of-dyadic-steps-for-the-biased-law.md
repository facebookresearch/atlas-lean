# Density of dyadic steps for the biased law

Fix $0<p<1$ and let $\nu_p$ be the law with prescribed dyadic masses on $X=\mathbb R/\mathbb Z$. The indicators of the cells $I_{k,d}=[k/2^d,(k+1)/2^d)$, over all integers $d\ge1$ and $0\le k<2^d$, span a dense subspace of $L^1(X,\nu_p)$. By definition the norm is $\|g\|_1=\int_X |g|\,d\nu_p$.

## Depends on

- [Integer multiplication and digit cells on the circle](circle-multiplication-and-digit-cells.md)
- [The law with prescribed dyadic masses](law-with-prescribed-dyadic-masses.md)
- [Indicator functions](../../../MeasureTheory/measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/indicator.md)
- [The space of integrable functions](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) at exponent $1$.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [A forward generator for circle multiplication](forward-generator-for-circle-multiplication.md) with $m=2$.
- [Approximation in measure by a generating ring](../../../MeasureTheory/measures/measures-and-countable-additivity/symmetric-difference-distance-on-measurable-sets/approximation-in-measure-by-a-generating-ring.md) for the ring of finite unions of dyadic cells.
- [Density of simple functions](../../../MeasureTheory/lp-spaces/density-of-simple-functions-in-lp/lp-simple-functions-dense.md) at exponent $1$.

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=59), École normale supérieure course notes, 20 February 2010 version, E.6.34, solution B(4), p. 59, final sentence, for density in $L^1(X,\nu_p)$; Lemma 9.8, p. 87, for indicator approximation in a generating algebra.
- Mathlib, [`MeasureTheory.exists_measure_symmDiff_lt_of_generateFrom_isSetRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/MeasuredSets.lean#L84-L90), for approximation in symmetric difference under a finite measure, with a countable cover modulo null sets from the generating ring.
