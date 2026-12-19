# Spectral criterion for unitarity

In a complex unital topological star algebra admitting a continuous functional calculus for normal elements, $u$ is unitary if and only if it is normal and every point of its complex spectrum has modulus one. Here normal means $u^{\ast}u=uu^{\ast}$ and unitary means both products are $1_A$. The spectrum consists of scalars $z\in\mathbb C$ for which $z1_A-u$ is not invertible.

## Idea

On the circle the complex conjugate is the multiplicative inverse. The calculus turns that scalar identity into the two unitary identities.

## Statements

- [Normal elements with spectrum on the unit circle](normal-elements-with-spectrum-on-the-unit-circle.md) (`unitary_iff_isStarNormal_and_spectrum_subset_unitary`)

## In Mathlib

- [The unitary exponential of an imaginary multiple of a self-adjoint element](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/Exponential.lean#L37 "selfAdjoint.expUnitary") (`Analysis/CStarAlgebra/Exponential`)
- [Linear span of the unitary elements](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/Unitary/Span.lean#L107 "CStarAlgebra.span_unitary") (`Analysis/CStarAlgebra/Unitary/Span`)
