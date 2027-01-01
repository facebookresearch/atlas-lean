# Poincaré–Birkhoff–Witt theorem

For a Lie algebra over any field, the associated graded algebra of its universal enveloping algebra is its symmetric algebra.

Let $k$ be a [field](../../rings-and-fields/field.md) and $\mathfrak g$ a [Lie algebra](../finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/lie-algebra.md) over $k$, and give its [universal enveloping algebra](../universal-enveloping-algebra.md) $U(\mathfrak g)$ its [degree filtration](../../not-yet-classified/filtration/degree-filtration.md) $(F_n U(\mathfrak g))_{n \ge 0}$. Its [associated graded algebra](../../graded-structures/associated-graded/associated-graded.md) $\operatorname{gr} U(\mathfrak g)$ is commutative, and the map sending each $x \in \mathfrak g$ to the class of its image in $F_1 U(\mathfrak g)/F_0 U(\mathfrak g)$ extends to a surjective algebra homomorphism $\varphi\colon S(\mathfrak g) \to \operatorname{gr} U(\mathfrak g)$ from the [symmetric algebra](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/symmetric-algebra.md) of $\mathfrak g$.

**Theorem (Poincaré, Birkhoff and Witt).** The homomorphism $\varphi$ is an isomorphism.

## Remarks

The source's claims beyond the statement above.

The source also restates the theorem in terms of a basis: for a totally ordered basis of $\mathfrak g$, the ordered monomials form a basis of $U(\mathfrak g)$, as [Ordered Basis](../../not-yet-classified/basis/ordered-basis.md) states over any commutative ring; in particular $\mathfrak g \to U(\mathfrak g)$ is injective, as the page on the [injectivity of the canonical map of a Lie algebra with a basis](../../not-yet-classified/basis/injective-of-basis.md) states.

## Depends on

- [Lie algebra](../finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/lie-algebra.md)
- [Field](../../rings-and-fields/field.md)
- [Universal enveloping algebra of a Lie algebra](../universal-enveloping-algebra.md)
- [Degree Filtration](../../not-yet-classified/filtration/degree-filtration.md)
- [Commutators of generators lie in the first stage of the degree filtration](../../not-yet-classified/filtration/commutator-mem-degree-filtration.md)
- [Associated Graded](../../graded-structures/associated-graded/associated-graded.md)
- [The symmetric algebra of a semimodule](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/symmetric-algebra.md)
- [Extending a linear map out of the generators](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/universal-property.md)
- [Degree-lowering commutators make the associated graded algebra commutative](../../graded-structures/associated-graded/mul-comm-of-commutator-mem.md)

## Proof depends on

- [Ordered Basis](../../not-yet-classified/basis/ordered-basis.md) (the ordered monomials form a basis of $U(\mathfrak g)$)
- [A basis of a module gives a monomial basis of its symmetric algebra](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/monomial-basis.md) (the monomials form a basis of $S(\mathfrak g)$)

## Expansion

A good expansion links the page of the ATLAS declaration `UniversalEnvelopingAlgebra.PBW.degreeFiltration_eq_orderedDegreeSpan`, which states that for an ordered basis the ordered monomials of degree at most $n$ span $F_n U(\mathfrak g)$.

## Sources

- P. Etingof, *Lie groups and Lie algebras*, 2026.
