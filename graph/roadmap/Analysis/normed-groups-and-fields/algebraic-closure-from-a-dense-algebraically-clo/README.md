# Algebraic closure from a dense algebraically closed field

Let $K$ be an algebraically closed field and $L$ a complete nontrivially normed ultrametric field of characteristic zero equipped with a $K$-algebra structure. If the image of $K$ is dense in $L$, then $L$ is algebraically closed. Write $i:K\to L$ for the structure map. Ultrametric means the distance satisfies the maximum form of the triangle inequality; nontrivial means the norm is not identically one on nonzero elements.

## Idea

Polynomial approximation transfers information from coefficients in the dense subfield. Completeness is what permits increasingly accurate approximations to give roots in the target.

## Statements

- [Density and completeness in an ultrametric field](density-and-completeness-in-an-ultrametric-field.md) (`IsAlgClosed.of_denseRange`)

## In Mathlib

- [Approximation of roots from nearby polynomial coefficients](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Field/Approximation.lean#L52 "Polynomial.exists_roots_norm_sub_lt_of_norm_coeff_sub_lt") (`Analysis/Normed/Field/Approximation`)
