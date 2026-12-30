# Comparison lemma for connected weight-graded twisted tensor products

Let $K$ be a field. A *weight grading* of a cochain complex $V$ of $K$-vector spaces is a decomposition $V=\bigoplus_{w\ge 0}V^{(w)}$ into subcomplexes. A *connected weight-graded dg algebra* is an augmented dg algebra $A$ with a weight grading such that $A^{(v)}A^{(w)}\subseteq A^{(v+w)}$, $A^{(0)}=K\cdot 1$ and the augmentation vanishes on $A^{(w)}$ for $w\ge 1$. A *connected weight-graded dg coalgebra* is a coaugmented dg coalgebra $C$ with a weight grading such that $\Delta(C^{(w)})\subseteq\bigoplus_{u+v=w}C^{(u)}\otimes C^{(v)}$ for every $w$, $C^{(0)}=K\cdot 1$ and the counit vanishes on $C^{(w)}$ for $w\ge 1$. Maps of either kind, and twisting cochains, *preserve weight* when they send each weight-$w$ part into the weight-$w$ part.

Let $C,C'$ be connected weight-graded dg coalgebras, $A,A'$ connected weight-graded dg algebras, $\tau\colon C\to A$ and $\tau'\colon C'\to A'$ weight-preserving twisting cochains, $g\colon C\to C'$ a weight-preserving morphism of coaugmented dg coalgebras and $f\colon A\to A'$ a weight-preserving morphism of augmented dg algebras with $\tau'\circ g=f\circ\tau$. Then $g\otimes f\colon C\otimes_\tau A\to C'\otimes_{\tau'}A'$ is a chain map, and if two of $g$, $f$ and $g\otimes f$ are quasi-isomorphisms, so is the third.

## Expansion

A good expansion first checks the hypotheses on the weight gradings and the three implications against Chapter 2 of Loday and Vallette, where the section and page are still to be identified. It then has a page for connected weight-graded dg algebras and coalgebras, one for the filtration of a twisted tensor product by the weight of $C$ and its associated graded complex, and one for each of the three implications.

## Depends on

- [Twisted tensor product along a twisting cochain](twisted-tensor-product.md)
- [Functoriality of twisted tensor products](functoriality-of-twisted-tensor-products.md)
- [Conilpotent coaugmented dg coalgebras](conilpotent-dg-coalgebra.md)
- [DG algebras](../../../Algebra/not-yet-classified/dgalgebra.md)
- [Quasi-isomorphisms of complexes](../complexes-and-homology/homology-sequences-and-functoriality/quasi-isomorphisms-of-complexes/statement.md)

## Proof depends on

- [Filtered complexes](../spectral-sequences/spectral-sequences-of-filtered-complexes/filtered-complexes.md)
- [Convergence and extensions](../spectral-sequences/convergence-and-extensions.md)
- [Exact couples for length filtrations](../spectral-sequences/exact-couples.md)

## Sources

- J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften 346, Springer, 2012, Chapter 2 (comparison lemma for twisted tensor products), [doi:10.1007/978-3-642-30362-3](https://doi.org/10.1007/978-3-642-30362-3) (not read; unverified).
