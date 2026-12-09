# Relabeling forbidden graphs and hosts

Let $\mathcal F$ be a finite forbidden family and $V$ a set of $n$ vertices. Choose a bijection $V\to[n]$ to relabel a host $G$ on $V$ as $G'$ on $[n]$. Replace each $F\in\mathcal F$ by an isomorphic graph $F'$, and let $\mathcal F'$ be the family of these replacements. Then $G$ avoids every member of $\mathcal F$ if and only if $G'$ avoids every member of $\mathcal F'$, and $|E(G)|=|E(G')|$. Thus the supremum of admissible edge counts is independent of both choices of labels.

## Proof sketch

For each forbidden graph, a copy in the old host transports to a copy in the new one by composing with the two isomorphisms; their inverses give the converse. The host bijection also gives a bijection of edge sets. Transporting all hosts in both directions therefore gives the same set of admissible edge counts, even if that set is empty.

## Depends on

- [Freeness for a finite forbidden family](forbidden-family-freeness.md)
- [The family extremal number on labelled hosts](labelled-family-extremal-number.md)

## Sources

- [Mathlib, `free_congr` for isomorphisms of both the forbidden graph and the host](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Copy.lean#L375-L384)
- [Mathlib, transport along a vertex bijection and `Iso.card_edgeFinset_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Extremal/Basic.lean#L83-L98)
- [Mathlib, the supremum over an image (`Finset.sup_image`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Lattice/Fold.lean#L64-L71)
- [Ten Proofs, relabeling a finite graph in `encodeFiniteGraph`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L612-L615)
