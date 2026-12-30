# The symmetrization map is an isomorphism

Let $k$ be a [field](../../rings-and-fields/field.md) of [characteristic](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) zero and $\mathfrak g$ a [Lie algebra](../finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/lie-algebra.md) over $k$. An element $z \in \mathfrak g$ acts on the [universal enveloping algebra](../universal-enveloping-algebra.md) $U(\mathfrak g)$ by $a \mapsto za - az$ and on the [symmetric algebra](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/symmetric-algebra.md) $S(\mathfrak g)$ by the [derivation](../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md) that extends $y \mapsto [z, y]$ on $\mathfrak g$; these are the *adjoint actions* of $\mathfrak g$. The *symmetrization map* $\sigma\colon S(\mathfrak g) \to U(\mathfrak g)$ is the linear map given on products of elements $y_1, \ldots, y_n \in \mathfrak g$ by

$$
\sigma(y_1 \cdots y_n) = \frac{1}{n!} \sum_{s \in S_n} y_{s(1)} \cdots y_{s(n)},
$$

the sum running over the [symmetric group](../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md) $S_n$; this defines $\sigma$ on $S(\mathfrak g)$ because the right side is symmetric and multilinear in $y_1, \ldots, y_n$.

**Corollary.** The map $\sigma$ is a linear isomorphism, and it commutes with the adjoint actions of $\mathfrak g$.

## Depends on

- [Lie algebra](../finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/lie-algebra.md)
- [Field](../../rings-and-fields/field.md)
- [Characteristic of a field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Universal enveloping algebra of a Lie algebra](../universal-enveloping-algebra.md)
- [The symmetric algebra of a semimodule](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/symmetric-algebra.md)
- [Symmetric group: the group of permutations of a set](../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [A relative derivation with values in a semimodule](../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md)

## Proof depends on

- [Poincaré–Birkhoff–Witt theorem](pbw-graded-form.md) (that $\varphi$ is an isomorphism)

## Expansion

A good expansion adds a page stating that a linear map between exhaustively filtered vector spaces whose associated graded map is bijective is itself bijective, which the source's proof of the corollary uses. The source asserts the compatibility of $\sigma$ with the adjoint actions without proof.

## Sources

- P. Etingof, *Lie groups and Lie algebras*, 2026.
