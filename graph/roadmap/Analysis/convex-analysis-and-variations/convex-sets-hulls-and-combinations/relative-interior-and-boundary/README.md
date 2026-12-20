# Relative interior and boundary

Let $P$ be an affine space over a module for a ring $K$, with a topology on $P$. For $S\subseteq P$, form its affine span $A$ over $K$. The intrinsic interior of $S$ is the image in $P$ of the interior of $S$ regarded as a subset of $A$ with the subspace topology.

## Idea

An ordinary line segment has empty interior in the plane. Measuring interior along its supporting line instead retains the points between its endpoints.

## Statements

- [Interior relative to the affine span](interior-relative-to-the-affine-span.md) (`intrinsicInterior`)

## In Mathlib

- [`intrinsicFrontier`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Intrinsic.lean#L65 "intrinsicFrontier") — The boundary in the affine span (`Mathlib/Analysis/Convex/Intrinsic`).
