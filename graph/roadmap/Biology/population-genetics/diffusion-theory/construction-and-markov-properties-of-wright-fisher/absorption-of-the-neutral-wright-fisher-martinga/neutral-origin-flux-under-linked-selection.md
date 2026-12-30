# Expected origin flux of neutral fixers under linked selection

Use the genealogy of the $M_t$ copies at generation $t$ in the
[ancestor partition](neutral-fixation-under-linked-selection.md). Each
transmitted copy receives a distinct neutral mark with probability
$u \in [0,1]$, independently of the genealogy. Track each mark through
its bearer's descendants without recurrence or back mutation. Let $F_t$
count the marks introduced in generation $t$ that eventually fix.

The target is $\mathbb E[F_t]=u$ even when selection acts at linked sites.
The count is by generation of origin, not by the generation in which the
mutation reaches fixation.

## Depends on

- [Eventual ancestry and neutral fixation under linked selection](neutral-fixation-under-linked-selection.md)
- [Integration of nonnegative random variables](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Integration of a sum of nonnegative functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md)
- [Integral of an indicator times a constant](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)

## Expansion

Specify the law of the mutation indicators on the copies and how distinct
mutations are inherited. State the expected number of new mutations
$M_t u$ separately from the expected number that eventually fix. Cover
$u=0$ without conditioning on a mutation occurring.

## Sources

- For the expectation of a count only: Mathlib, [integration of nonnegative sums](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Lebesgue/Add.lean#L362-L368) and [integration of indicators](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean#L540-L542).
- Background: [C. W. Birky and J. B. Walsh, *Effects of linkage on rates of molecular evolution*, Proceedings of the National Academy of Sciences USA (1988)][birky1988linkage] (not read; unverified).

[birky1988linkage]: https://pubmed.ncbi.nlm.nih.gov/3413105/
