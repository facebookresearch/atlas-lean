# Attainment of the family extremal number

Fix a finite forbidden family $\mathcal F$ and a natural number $n$. If at least one $\mathcal F$-free graph on $[n]$ exists, there is such a graph $G$ with

$$
|E(G)|=\operatorname{ex}(n,\mathcal F).
$$

Among the $\mathcal F$-free hosts on $[n]$, the ones attaining this value are exactly those with at least as many edges as every other admissible host. If there is no admissible host, the value $0$ is not attained.

## Proof sketch

Apply the finite-supremum attainment lemma to the nonempty set of admissible hosts, with weight $G\mapsto |E(G)|$. Its witness has edge count equal to the supremum. Thus comparing a host with every admissible host is equivalent to comparing it with one attaining the supremum.

## Depends on

- [The family extremal number on labelled hosts](labelled-family-extremal-number.md)

## Sources

- [Mathlib, `Finset.exists_mem_eq_sup` for an arbitrary nonempty finite set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Lattice/Fold.lean#L768-L771)
- [Ten Proofs, `Finset.exists_mem_eq_sup` in the nonempty branch of `finiteNatSup_sixteenth_power_le`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L9209-L9219)
- [Mathlib, `IsExtremal` and `exists_isExtremal_iff_exists`, with the predicate taken to be family-freeness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Extremal/Basic.lean#L37-L55)
