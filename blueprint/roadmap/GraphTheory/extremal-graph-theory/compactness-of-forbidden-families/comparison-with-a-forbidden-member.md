# Comparison with a forbidden member

Let $\mathcal F$ be a finite forbidden family and let $F\in\mathcal F$. Then for every $n\in\mathbb N$,

$$
\operatorname{ex}(n,\mathcal F)\le\operatorname{ex}(n,F).
$$

## Proof sketch

Every $\mathcal F$-free host avoids $F$. Thus the admissible hosts for $\mathcal F$ form a subset of the admissible hosts for $\{F\}$. Taking the supremum of the same edge-count function over the smaller set cannot increase it. The singleton reduction identifies the larger supremum with $\operatorname{ex}(n,F)$.

## Depends on

- [The family extremal number on labelled hosts](labelled-family-extremal-number.md)
- [Extremal number for one forbidden graph](../extremal-number-for-one-forbidden-graph.md)

## Proof depends on

- [The extremal number of a singleton family](singleton-family-extremal-number.md)

## Sources

- [Ten Proofs, `FamilyFree.member`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L37-L41)
- [Mathlib, monotonicity of a finite supremum under inclusion (`Finset.sup_mono`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Lattice/Fold.lean#L155-L159)
