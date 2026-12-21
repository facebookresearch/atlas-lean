# Radon's and Helly's theorems

For a family $p:I\to E$ in a vector space over a linearly ordered field, suppose the family is affinely dependent: there is a nonzero finite relation among its vectors whose coefficients sum to zero. Then some $J\subseteq I$ has the property that the convex hulls of $p(J)$ and $p(I\setminus J)$ meet.

## Idea

Split the coefficients of an affine dependence according to sign. Balancing and normalising the two sides gives two convex combinations representing the same point.

## Statements

- [A partition with intersecting convex hulls](a-partition-with-intersecting-convex-hulls.md) (`Convex.radon_partition`)

## In Mathlib

- [`Convex.helly_theorem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Radon.lean#L145 "Convex.helly_theorem") — The finite intersection criterion of Helly (`Mathlib/Analysis/Convex/Radon`).
