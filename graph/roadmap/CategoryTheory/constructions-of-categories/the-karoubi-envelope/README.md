# The Karoubi envelope

For a category $C$, the Karoubi envelope has objects $(X,p)$ with $p:X\to X$ idempotent. A map from $(X,p)$ to $(Y,q)$ is an arrow $f:X\to Y$ satisfying $q\circ f\circ p=f$. Composition is inherited from $C$ and the identity on $(X,p)$ is $p$.

## Idea

The idempotent itself acts as an identity on its formal image, whether or not a splitting was chosen in the original category.

## Statements

- [The Karoubi envelope: definition](statement.md) (`CategoryTheory.Idempotents.Karoubi`)
- [Splitting an idempotent as a retract](retract-of-an-idempotent.md) (`CategoryTheory.IsIdempotentComplete.idempotents_split`)
