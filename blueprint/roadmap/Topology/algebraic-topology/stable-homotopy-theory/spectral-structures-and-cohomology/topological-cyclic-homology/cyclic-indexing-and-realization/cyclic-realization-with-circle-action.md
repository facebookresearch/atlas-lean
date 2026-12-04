# Cyclic realization with its circle action

Suppose $\mathcal C$ admits geometric realizations of simplicial diagrams. For a cyclic diagram $F:N(\Lambda^{\mathrm{op}})\to\mathcal C$, define its circle-action realization by restricting to the paracyclic index and taking

$$|F|_{\mathrm{cyc}}=\operatorname{colim}_{N(\Lambda_\infty^{\mathrm{op}})}F.$$

The cyclic descent data supplies its coherent $\mathbb T$-action. This constructs a functor $\operatorname{Fun}(N\Lambda^{\mathrm{op}},\mathcal C)\to\operatorname{Fun}(B\mathbb T,\mathcal C)$, with $B\mathbb T$ the topological circle classifying homotopy type.

## Construction

The period-one quotient identifies cyclic diagrams with $B\mathbb Z$-equivariant paracyclic diagrams. The colimit is equivariant for that central action. Passing to its equivariant objects yields an action indexed by $B(B\mathbb Z)=B\mathbb T$. Existence and the underlying colimit follow from simplex cofinality.

## Depends on

- [Cyclic diagrams in an infinity-category](cyclic-object-in-infinity-category.md)
- [The cyclic nerve classifies the circle](cyclic-index-circle-classifying-space.md)
- [Colimit in an infinity-category](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Proof depends on

- [The opposite simplex embedding is cofinal](paracyclic-simplex-cofinality.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), PropositionB.5 p384, complete equivariant-colimit construction.
