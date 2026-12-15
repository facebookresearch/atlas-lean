# Canonical decomposition of a finite-dimensional semisimple module

Let $k$ be an algebraically closed [field](../../../rings-and-fields/field.md), let $A$ be an algebra over $k$, and let $V$ be a [finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) over $k$ with a [semisimple](../../simple-and-semisimple-modules/complements.md) left $A$-module structure. Let $\mathcal{X}$ be a set of representatives of the isomorphism classes of [simple left $A$-modules](../../simple-module.md). Then the natural map

$$
\bigoplus_{X \in \mathcal{X}} \operatorname{Hom}_A(X, V) \otimes_k X \to V,
$$

given by $g \otimes x \mapsto g(x)$ for $g \in \operatorname{Hom}_A(X, V)$ and $x \in X$, is an isomorphism of left $A$-modules.

## Depends on

- [Semisimple modules and complements](../../simple-and-semisimple-modules/complements.md)
- [Field](../../../rings-and-fields/field.md)
- [Simple module over a ring](../../simple-module.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Proof depends on

- [Schur's lemma over an algebraically closed field](../../../../RepresentationTheory/finite-group-representations/schur-s-lemma-and-multiplicities/schur-lemma-algebraically-closed.md)

## Expansion

- Prove that the natural map $\bigoplus_{X} \operatorname{Hom}_A(X, V) \otimes_k X \to V$ is an isomorphism of left $A$-modules (Etingof et al., §3.1, Remark 3.1.3, p. 43).

## Sources

- P. Etingof et al., [*Introduction to representation theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, §3.1, Remark 3.1.3, p. 43.
