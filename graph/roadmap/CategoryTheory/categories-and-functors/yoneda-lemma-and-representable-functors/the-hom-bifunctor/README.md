# The hom bifunctor

For a category $C$ the hom bifunctor from $C^{\mathrm{op}}\times C$ to sets in the hom-universe of $C$ sends $(X,Y)$ to the arrows $X\to Y$. Given $a:X'\to X$ and $b:Y\to Y'$, the induced function sends $h$ to $b\circ h\circ a$.

## Idea

Changing the source requires precomposition; changing the target requires postcomposition. This explains the opposite category in the first argument.

## Statements

- [The hom bifunctor: definition](statement.md) (`CategoryTheory.Functor.hom`)
