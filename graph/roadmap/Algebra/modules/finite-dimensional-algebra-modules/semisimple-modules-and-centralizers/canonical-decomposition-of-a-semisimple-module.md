# Canonical decomposition of a finite-dimensional semisimple module

Let $V$ be a [finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) with a semisimple left $A$-module structure, where $A$ is an algebra. Let $\mathcal{X}$ be a set of representatives of the isomorphism classes of [simple left $A$-modules](../../simple-module.md). Then the natural map

$$
\bigoplus_{X \in \mathcal{X}} \operatorname{Hom}_A(X, V) \otimes X \to V,
$$

given by $g \otimes x \mapsto g(x)$ for $g \in \operatorname{Hom}_A(X, V)$ and $x \in X$, is an isomorphism of left $A$-modules. The case $V = 0$ is included.

## Depends on

- [Simple module over a ring](../../simple-module.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Proof depends on

- [Schur’s lemma for the endomorphism ring of a simple module](../../simple-and-semisimple-modules/schur-endomorphisms.md)

## Expansion

Prove that the map is an isomorphism.

## Sources

Source: P. Etingof et al., [*Introduction to representation theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, §3.1, Remark 3.1.3, p. 43.
