# Interpolants from resolution refutations

Let $A$ and $B$ be sets of propositional clauses. For every finite [set-clause resolution refutation](../craig-interpolation/resolution-refutations-with-set-clauses.md) $\Pi$ of $A\cup B$, let $I$ be the [McMillan label](../craig-interpolation/mcmillan-labels-of-a-resolution-dag.md) of its empty-clause sink. Then $I$ is an interpolant for the split: it uses only variables occurring in both $A$ and $B$, every total Boolean valuation satisfying all clauses of $A$ makes $I$ true, and every total Boolean valuation satisfying all clauses of $B$ makes $I$ false. The label is fixed by the given proof, not chosen separately for each valuation.

## Proof sketch

Apply the partial-interpolant invariant at the empty clause. Both disjunctions of residual literals are empty and hence false. The two entailments become $A\models I$ and $B\models\neg I$; the vocabulary inclusion is already part of the invariant.

## Remarks

For refutations supplied as checked arrays of ordered literal lists, see [semantic correctness](extract-correct.md), [the shared-variable bound](input-vars-extract-subset.md) and [the gate-slot and literal-cell bound](storage-size-extract-le.md). Array resolution concatenates the filtered parent lists, so it can retain duplicate literals where set union leaves just one. [Constructing the shared circuit from preclassified input](../craig-interpolation/constructing-labels-of-a-preclassified-resolution-dag.md) has a separate time bound; neither storage size nor semantic correctness is a running-time bound for proof checking or evaluation.

## Depends on

- [McMillan labels of a resolution refutation](../craig-interpolation/mcmillan-labels-of-a-resolution-dag.md)

## Proof depends on

- [The partial-interpolant invariant at a resolution vertex](../craig-interpolation/partial-interpolant-invariant-for-resolution.md)

## Sources

- K. L. McMillan, [“Interpolation and SAT-Based Model Checking”](https://mcmil.net/pubs/CAV03.pdf), CAV 2003, §2, Theorem 2 for the refutation of Definition 1 and the labels of Definition 2.
