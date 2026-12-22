# The image of an abelian group homomorphism

For an additive homomorphism between abelian groups in Lean’s lowest universe (`Type`), the image object is the subgroup of the target consisting of the values attained by the homomorphism, with the induced addition.

## Idea

The homomorphism factors as a surjection onto its image subgroup followed by the inclusion into the target. This is the least factorisation through a monomorphism: for any other such factorisation, the image subgroup maps uniquely to the intermediate group over the target.

## Statements

- [The image of an abelian group homomorphism — definition](statement.md) (`AddCommGrpCat.image`)
