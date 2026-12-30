# Fixation of a uniformly placed neutral mutation under linked selection

Fix a generation $t$ with $M_t \ge 1$ copies of a site. Each later
generation is nonempty, and each copy has one parent at this site in the
preceding generation. Selection at linked sites may affect reproduction,
but the allele at this site does not. For each copy $c$ in generation $t$,
let $A_c$ be the measurable event that from some later generation onward
all copies at the site descend from $c$. Assume that almost surely exactly
one copy has this property.

For the fixation question, put a new neutral mutation on one copy chosen
uniformly and independently of the genealogy. A descendant inherits the
mutation exactly when it descends from the marked copy at this site; there
is no recurrent or back mutation. The targets are the partition identity

$$\sum_{c=1}^{M_t} \mathbb P(A_c) = 1$$

and a fixation probability of $1/M_t$ for this mutation. The latter
probability averages over the placement. It is not a claim that each
specified copy has probability $1/M_t$ of being the eventual ancestor.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independence of events and random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Finite additivity for disjoint measurable events](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)

## Expansion

Specify the parent maps at the neutral site. State the measurable ancestor
partition separately from the uniform placement result, identifying fixation
with descent from the marked copy. Include $M_t=1$.

For the distinction between origin and completion, the conversion to years
and the comparisons with selection, see [neutral substitution rates](README.md#neutral-substitution-rates).

## Sources

- For the event identities only: Mathlib, [finite additivity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Basic.lean#L149-L151) and [probability of an intersection of independent events](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Independence/Basic.lean#L583-L585).
- Background: [C. W. Birky and J. B. Walsh, *Effects of linkage on rates of molecular evolution*, Proceedings of the National Academy of Sciences USA (1988)][birky1988linkage] (not read; unverified).

[birky1988linkage]: https://pubmed.ncbi.nlm.nih.gov/3413105/
