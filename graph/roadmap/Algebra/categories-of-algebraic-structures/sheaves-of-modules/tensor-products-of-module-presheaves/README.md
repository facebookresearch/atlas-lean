# Tensor products of module presheaves

Fix a category $C$, a presheaf of commutative rings $R$ on $C$, and two presheaves $M,N$ of $R$-modules. The ring and module carriers lie in the same universe $u$. At each object $U$, their tensor has value $M(U)\otimes_{R(U)}N(U)$. Along an arrow $V\to U$, it restricts a pure tensor by restricting its two factors and tensoring them over $R(V)$.

## Idea

The base ring of the tensor product varies with the object, so restriction must use the homomorphism between the two rings of sections.

## Statements

- [Tensor products of module presheaves — definition](statement.md) (`PresheafOfModulesOfCommRing.Monoidal.tensorObj`)
