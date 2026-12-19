# Bumps supported in a prescribed neighbourhood

In a finite-dimensional real normed space, let $S$ be a neighbourhood of $x$. For each finite or infinite differentiability order $n$, there is a $C^n$ real-valued function with compact support, topological support contained in $S$, values in $[0,1]$, and value $1$ at $x$.

## Idea

The neighbourhood need not have a special shape. A bump supported in a small ball inside it suffices to isolate the chosen point.

## Statements

- [A smooth compactly supported cutoff](a-smooth-compactly-supported-cutoff.md) (`exists_contDiff_tsupport_subset`)

## In Mathlib

- [The centre and radii determining a bump](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/BumpFunction/Basic.lean#L70 "ContDiffBump") (`BumpFunction/Basic`)
- [A radial construction in a real inner product space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/BumpFunction/InnerProduct.lean#L35 "ContDiffBumpBase.ofInnerProductSpace") (`BumpFunction/InnerProduct`)
- [Normalising a bump by its integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/BumpFunction/Normed.lean#L35 "ContDiffBump.normed") (`BumpFunction/Normed`)
