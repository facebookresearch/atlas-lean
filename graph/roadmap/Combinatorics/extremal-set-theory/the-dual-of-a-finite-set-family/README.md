# The dual of a finite set family

Let $X$ be a finite set and $\mathcal A$ a finite family of finite sets on the same type, with decidable equality of elements. The dual family relative to $X$ consists of the subfamilies $\{A\in\mathcal A:x\in A\}$ as $x$ ranges over $X$. Equal subfamilies are included only once.

## Idea

Write the membership relation in a table with one row per set and one column per point. The new family reads the columns as subsets of the row labels.

## Statements

- [The dual of a finite set family](the-dual-of-a-finite-set-family.md) (`Finset.dualFamily`)

## In Mathlib

- [`Finset.vcDim_dualFamily_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SetFamily/DualVC.lean#L159 "Finset.vcDim_dualFamily_le") — A bound on the VC dimension after exchanging the roles of sets and points.
