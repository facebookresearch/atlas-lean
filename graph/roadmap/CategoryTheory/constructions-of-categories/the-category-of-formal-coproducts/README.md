# The category of formal coproducts

Given a category $C$, a formal coproduct is an indexed family $(X_i)_{i\in I}$ of its objects. A morphism to $(Y_j)_{j\in J}$ consists of a function $u:I\to J$ and arrows $X_i\to Y_{u(i)}$. Identities use the identity index function and identity arrows; composition composes the index maps and corresponding arrows.

## Idea

The family exists as a formal object even when the original category has no coproduct for that index set.

## Statements

- [The category of formal coproducts: definition](statement.md) (`CategoryTheory.Limits.FormalCoproduct.category`)
