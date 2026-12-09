# Smooth section of a vector bundle

Let $M$ be a charted space with a model with corners $I$ on a normed space $E$ over a nontrivially normed field $k$, let $V\to M$ be a fibre bundle whose model fibre is a normed $k$-space $F$, and let $n\in\mathbb{N}\cup\{\infty,\omega\}$. A $C^n$ section of $V$ chooses $\sigma(x)\in V_x$ for every $x\in M$ so that the map $x\mapsto(x,\sigma(x))$ from $M$ to the total space is $C^n$. Here the total space is charted by trivializations followed by charts of $M$.

## Idea

A section picks a vector in each fibre, much as a vector field picks a tangent vector at each point. In a local trivialization a section becomes an ordinary function $U\to F$, and smoothness of the section means smoothness of these local functions.

A local frame on $U$ is a family of sections whose values form a basis of every fibre over $U$. Over $U$, any section can then be written as a combination of the frame with scalar coefficient functions.

Some operations on sections are linear over functions at a point, or "tensorial"; examples are the difference of two covariant derivatives and the torsion of a connection. For such an operation, the result depends only on the value of the section at that point. This is how an operation on sections becomes a map between fibres.

## Statements

- [Cⁿ section of a fibre bundle](cn-section-of-a-fibre-bundle.md)
- [Cⁿ local frame on a set](local-frame-on-a-set.md) — families of sections that give a basis of each fibre.
- [A tensorial operation depends only on the value at the point](tensorial-operation-depends-on-value.md) — why tensorial operations on sections act on fibres.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.lean#L285 "ContMDiffSection").
- Mathlib, [`Mathlib/Geometry/Manifold/VectorBundle/LocalFrame.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/LocalFrame.lean#L128 "IsLocalFrameOn").
- Mathlib, [`Mathlib/Geometry/Manifold/VectorBundle/Tensoriality.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Tensoriality.lean#L133 "TensorialAt.pointwise").
