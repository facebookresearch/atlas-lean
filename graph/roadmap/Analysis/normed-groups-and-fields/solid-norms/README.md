# Solid norms

A norm on a lattice equipped with the structure of a normed additive commutative group is solid if $|x|≤|y|$ implies $‖x‖≤‖y‖$ for all $x,y$. Here $|x|=x\vee(-x)$ is the lattice supremum of $x$ and $-x$; it is not the real-valued norm.

## Idea

The order comparison is made before measuring size. In particular every point dominated in absolute value by an element of the centred unit ball stays in that ball.

## Statements

- [Norm monotonicity under absolute-value comparison](norm-monotonicity-under-absolute-value-compariso.md) (`HasSolidNorm`)

## In Mathlib

- [Thickening an upper set in a normed lattice](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Order/UpperLower.lean#L39 "IsUpperSet.thickening'") (`Analysis/Normed/Order/UpperLower`)
