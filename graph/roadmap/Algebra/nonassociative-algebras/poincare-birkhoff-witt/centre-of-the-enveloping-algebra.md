# Symmetrization maps the invariants of the symmetric algebra onto the centre of the enveloping algebra

Let $k$ be a [field](../../rings-and-fields/field.md) of [characteristic](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) zero and $\mathfrak g$ a [Lie algebra](../finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/lie-algebra.md) over $k$. Let $S(\mathfrak g)^{\mathrm{ad}\,\mathfrak g}$ be the subspace of the elements $x$ of the [symmetric algebra](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/symmetric-algebra.md) with $\mathrm{ad}\,z(x) = 0$ for every $z \in \mathfrak g$, for the adjoint action of $\mathfrak g$ on $S(\mathfrak g)$ described on the page on the [symmetrization map](symmetrization-map.md), filtered by degree. Let $Z(U(\mathfrak g))$ be the [centre](../../../GroupTheory/semigroups-and-monoids/commutation-ideals-and-units/centres-of-unital-multiplicative-structures/the-submonoid-of-central-elements.md) of the [universal enveloping algebra](../universal-enveloping-algebra.md), filtered by its intersections with the [degree filtration](../../not-yet-classified/filtration/degree-filtration.md) $(F_n U(\mathfrak g))_{n \ge 0}$.

**Corollary.** The symmetrization map restricts to an isomorphism of filtered vector spaces $\sigma_0\colon S(\mathfrak g)^{\mathrm{ad}\,\mathfrak g} \to Z(U(\mathfrak g))$, whose [associated graded](../../graded-structures/associated-graded/associated-graded.md) map is the algebra isomorphism $S(\mathfrak g)^{\mathrm{ad}\,\mathfrak g} \to \operatorname{gr} Z(U(\mathfrak g))$ obtained by restricting the isomorphism $\varphi$ of the [Poincaré–Birkhoff–Witt theorem](pbw-graded-form.md).

## Remarks

The source's claims beyond the statement above.

When $\mathfrak g = \mathrm{Lie}(G)$ for a connected Lie group $G$, this identifies the centre of $U(\mathfrak g)$, as a filtered vector space, with $S(\mathfrak g)^{\mathrm{Ad}\,G}$. The map $\sigma_0$ is in general not multiplicative; for finite-dimensional $\mathfrak g$, a theorem of Duflo provides a canonical filtered algebra isomorphism $Z(U(\mathfrak g)) \to S(\mathfrak g)^{\mathrm{ad}\,\mathfrak g}$ whose associated graded map is inverse to the restriction of $\varphi$.

## Depends on

- [Lie algebra](../finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/lie-algebra.md)
- [Field](../../rings-and-fields/field.md)
- [Characteristic of a field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Universal enveloping algebra of a Lie algebra](../universal-enveloping-algebra.md)
- [The symmetric algebra of a semimodule](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/symmetric-algebra.md)
- [Degree Filtration](../../not-yet-classified/filtration/degree-filtration.md)
- [Associated Graded](../../graded-structures/associated-graded/associated-graded.md)
- [The submonoid of central elements](../../../GroupTheory/semigroups-and-monoids/commutation-ideals-and-units/centres-of-unital-multiplicative-structures/the-submonoid-of-central-elements.md)
- [The symmetrization map is an isomorphism](symmetrization-map.md)
- [Poincaré–Birkhoff–Witt theorem](pbw-graded-form.md)

## Proof depends on

- [The symmetrization map is an isomorphism](symmetrization-map.md) (bijective and compatible with the adjoint actions)
- [Poincaré–Birkhoff–Witt theorem](pbw-graded-form.md) (that $\varphi$ is an isomorphism)

## Expansion

The source states the corollary without proof. A good expansion adds a page stating that the centre of $U(\mathfrak g)$ is its subalgebra of $\mathrm{ad}\,\mathfrak g$-invariant elements, and a page stating that the symmetrization map $\sigma$ maps the elements of $S(\mathfrak g)$ of degree at most $n$ onto $F_n U(\mathfrak g)$ for every $n$, with associated graded map $\varphi$.

## Sources

- P. Etingof, *Lie groups and Lie algebras*, 2026.
