# Laplacian as a sum of second derivatives

Let $E$ be a finite-dimensional real inner product space, $F$ a real normed space, and $f:E→F$. For a finite orthonormal basis $(e_i)$ of $E$, $Δ f(x)=∑_i D^2f(x)[e_i,e_i]$, using the total iterated Fréchet derivative of Mathlib. Here $\Delta$ is the real Laplacian; $x\in E$. Mathlib’s first derivative is defined as zero where the derivative does not exist, and the iterated derivative is formed recursively; do not impose twice differentiability as an extra hypothesis.

## Idea

The basis-dependent expression takes the trace of the second derivative. The Laplacian on the left does not require choosing a basis.

## Statements

- [An orthonormal-basis trace formula](an-orthonormal-basis-trace-formula.md) (`InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis`)
- [Laplacian of a difference](laplacian-of-a-difference.md) (`ContDiffAt.laplacian_sub`)

## In Mathlib

- [A continuous linear Laplacian operator from compatible derivative operators](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/DerivNotation.lean#L341 "LineDeriv.laplacianCLM") (`Analysis/Distribution/DerivNotation`)
