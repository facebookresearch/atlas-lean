# Strictly unitary pseudofunctors

Let $F:B\to C$ be a pseudofunctor between bicategories. For an object $x$ write $1_x$ for its identity 1-cell. Strict unitarity requires the equality $F(1_x)=1_{F(x)}$ for every $x$, and requires the unit comparison isomorphism of $F$ to be precisely the one induced by that equality. This imposes no equality in place of its composition comparison.

## Idea

The condition removes extra choices at identity arrows. It does not require preservation of binary composition by equality.

## Statements

- [Strictly unitary pseudofunctors](statement.md) (`CategoryTheory.StrictlyUnitaryPseudofunctor`)
- [The identity strictly unitary pseudofunctor](identity-strictly-unitary-pseudofunctor.md) (`CategoryTheory.StrictlyUnitaryPseudofunctor.id`)
- [Composition of strictly unitary pseudofunctors](composition-of-strictly-unitary-pseudofunctors.md) (`CategoryTheory.StrictlyUnitaryPseudofunctor.comp`)
