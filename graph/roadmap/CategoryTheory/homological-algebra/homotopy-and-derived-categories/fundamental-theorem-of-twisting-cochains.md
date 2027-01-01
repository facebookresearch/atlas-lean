# Fundamental theorem of twisting cochains for connected weight-graded objects

Let $K$ be a field. A *weight grading* of a cochain complex $V$ of $K$-vector spaces is a decomposition $V=\bigoplus_{w\ge 0}V^{(w)}$ into subcomplexes. A *connected weight-graded dg algebra* is an augmented dg algebra $A$ with a weight grading such that $A^{(v)}A^{(w)}\subseteq A^{(v+w)}$, $A^{(0)}=K\cdot 1$ and the augmentation vanishes on $A^{(w)}$ for $w\ge 1$. A *connected weight-graded dg coalgebra* is a coaugmented dg coalgebra $C$ with a weight grading such that $\Delta(C^{(w)})\subseteq\bigoplus_{u+v=w}C^{(u)}\otimes C^{(v)}$ for every $w$, $C^{(0)}=K\cdot 1$ and the counit vanishes on $C^{(w)}$ for $w\ge 1$; such a coalgebra is conilpotent. A twisting cochain $\tau\colon C\to A$ *preserves weight* when $\tau(C^{(w)})\subseteq A^{(w)}$ for every $w$.

Let $C$ be a connected weight-graded dg coalgebra, $A$ a connected weight-graded dg algebra and $\tau\colon C\to A$ a twisting cochain that preserves weight, with associated morphisms $f_\tau\colon\Omega C\to A$ and $g_\tau\colon C\to BA$ from the bar–cobar adjunction. The following are equivalent:

1. the twisted tensor product $C\otimes_\tau A$ is acyclic;
2. $g_\tau$ is a quasi-isomorphism;
3. $f_\tau$ is a quasi-isomorphism.

## Expansion

A good expansion first checks the hypotheses on the weight gradings and the list of equivalent conditions against Chapter 2 of Loday and Vallette, where the section and page are still to be identified. It then has a page for the weight gradings on $BA$ and $\Omega C$, and one for each of the two equivalences with the acyclicity of $C\otimes_\tau A$.

## Depends on

- [Twisted tensor product along a twisting cochain](twisted-tensor-product.md)
- [Bar–cobar adjunction through twisting cochains](bar-cobar-adjunction.md)
- [Conilpotent coaugmented dg coalgebras](conilpotent-dg-coalgebra.md)
- [DG algebras](../../../Algebra/not-yet-classified/dgalgebra.md)
- [Quasi-isomorphisms of complexes](../complexes-and-homology/homology-sequences-and-functoriality/quasi-isomorphisms-of-complexes/statement.md)

## Proof depends on

- [Acyclicity of the bar twisted tensor product](bar-twisted-tensor-product-acyclicity.md)
- [Acyclicity of the cobar twisted tensor product](cobar-twisted-tensor-product-acyclicity.md)
- [Functoriality of twisted tensor products](functoriality-of-twisted-tensor-products.md)
- [Comparison lemma for connected weight-graded twisted tensor products](comparison-lemma-for-twisted-tensor-products.md)
- [Filtered complexes](../spectral-sequences/spectral-sequences-of-filtered-complexes/filtered-complexes.md)
- [Convergence and extensions](../spectral-sequences/convergence-and-extensions.md)
- [Exact couples for length filtrations](../spectral-sequences/exact-couples.md)

## Sources

- J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften 346, Springer, 2012, Chapter 2 (fundamental theorem of twisting morphisms), [doi:10.1007/978-3-642-30362-3](https://doi.org/10.1007/978-3-642-30362-3) (not read; unverified).
