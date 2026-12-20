# A polynomial derivation with prescribed value on the indeterminate

Let $A$ be a commutative ring with identity, let $D:A\to A$ be a derivation and fix $v\in A[X]$. The $\mathbb Z$-linear derivation $\delta_v$ on $A[X]$ that acts by $D$ on constants and sends $X$ to $v$ is defined by

$$
\delta_v(f)=f^D+vf' \qquad (f\in A[X]),
$$

where $f^D$ applies $D$ [coefficient by coefficient](coefficient-derivation.md) and $f'$ differentiates in $X$ with the coefficients held fixed.

## Sources

- Pinned Mathlib: [Differential.implicitDeriv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/MapCoeffs.lean#L137 "Differential.implicitDeriv"), its [values on constants and the indeterminate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/MapCoeffs.lean#L142-L149) and the [formal derivative as a derivation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Derivation.lean#L34 "Polynomial.derivative'").
