# Minkowski functionals

For a set $S$ in a real vector space and a vector $x$, its gauge at $x$ is the real infimum of all $r>0$ for which $x\in rS$, with $rS=\{ry:y\in S\}$. The real infimum of the empty set is taken to be zero.

## Idea

For a Euclidean unit ball, dilating by a factor comparable to a vector’s norm puts the vector inside. Taking the infimum recovers the threshold without requiring it to be attained.

## Statements

- [The dilation gauge of a set](the-dilation-gauge-of-a-set.md) (`gauge`)

## In Mathlib

- [`egauge`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/EGauge.lean#L47 "egauge") — A gauge with values in the extended nonnegative reals (`Mathlib/Analysis/Convex/EGauge`).
