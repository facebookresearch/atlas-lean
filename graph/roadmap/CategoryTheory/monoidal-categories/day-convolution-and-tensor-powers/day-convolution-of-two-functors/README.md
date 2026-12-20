# Day convolution of two functors

For functors $F,G:C\to V$ between monoidal categories, a Day convolution is a chosen functor $H:C\to V$ with a transformation from the external tensor product $(X,Y)\mapsto F(X)\otimes G(Y)$ to $(X,Y)\mapsto H(X\otimes Y)$ exhibiting $H$ as a pointwise left Kan extension along the tensor functor of $C$.

## Idea

At a target object $Z$, all arrows $X\otimes Y\to Z$ contribute possible inputs to the convolution. The pointwise extension combines them compatibly rather than choosing a single decomposition of $Z$.

## Statements

- [Day convolution of two functors](statement.md) (`CategoryTheory.MonoidalCategory.DayConvolution`)
