# Symmetry test for a bounded operator on a Hilbert space

Let $H$ be a real or complex Hilbert space and $A:H\to H$ a bounded linear map. The equality $A^*=A$ with the Hilbert space adjoint holds if and only if

$$
\langle Au,v\rangle=\langle u,Av\rangle\qquad\text{for all }u,v\in H.
$$

## Sources

- [Mathlib, `ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L383-L386 "ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric") and the definition of [`LinearMap.IsSymmetric`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Symmetric.lean#L56-L59).
- J. K. Hunter and B. Nachtergaele, [*Applied Analysis*, Chapter 8](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=10), World Scientific (2001), §8.4, Definition 8.23 and the following equivalence, p. 197.
