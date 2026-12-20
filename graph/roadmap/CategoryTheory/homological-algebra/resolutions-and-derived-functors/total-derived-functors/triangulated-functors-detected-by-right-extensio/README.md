# Triangulated functors detected by right extensions

Let $C,H,D$ be preadditive pretriangulated categories with zero objects and additive integer shifts. Let $L:C\to H$ and $F:C\to D$ be triangulated functors commuting with shifts, and let $G:H\to D$ commute with shifts. Suppose $\alpha:GL\to F$ respects shifts. For each arrow of $H$, assume there is a distinguished triangle of $C$ on whose three objects $\alpha$ is invertible, with its first arrow sent by $L$ to an isomorphic arrow. Then $G$ preserves distinguished triangles.

## Idea

It suffices to replace the first arrow of a triangle by an isomorphic test arrow. Its distinguished completion is then determined up to isomorphism, and the three comparison components identify its image with a distinguished triangle.

## Statements

- [Triangulated functors detected by right extensions](statement.md) (`CategoryTheory.Functor.isTriangulated_of_rightExtension`)

## In Mathlib

- The dual triangulatedness criterion uses a shift-compatible comparison in the opposite direction: [`CategoryTheory.Functor.isTriangulated_of_leftExtension`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Derived/RightDerivedTriangulated.lean#L38 "CategoryTheory.Functor.isTriangulated_of_leftExtension").
