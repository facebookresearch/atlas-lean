# Segments and betweenness in affine spaces

Let $P$ be an affine space over a module for a partially ordered ring $R$. For points $x,y\in P$, their segment is the image of the parameter interval $0\le t\le1$ under the affine line map $t\mapsto x+t(y-x)$, with $y-x$ the displacement vector.

## Idea

Unlike a vector-space formula involving a sum of points, this parametrisation needs no origin: it starts at one endpoint and applies a scaled displacement.

## Statements

- [A segment in an affine space](a-segment-in-an-affine-space.md) (`affineSegment`)

## In Mathlib

- [`List.Wbtw`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/BetweenList.lean#L37 "List.Wbtw") — Betweenness for an ordered list of points (`Mathlib/Analysis/Convex/BetweenList`).
- [`segment`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Segment.lean#L50 "segment") — Segments in modules as weighted sums of endpoints (`Mathlib/Analysis/Convex/Segment`).
