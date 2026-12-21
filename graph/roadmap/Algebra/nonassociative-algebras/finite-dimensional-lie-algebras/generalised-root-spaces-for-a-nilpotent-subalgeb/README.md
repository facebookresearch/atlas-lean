# Generalised root spaces for a nilpotent subalgebra

Let $L$ be a Lie algebra over a commutative ring $R$ and $H$ a nilpotent Lie subalgebra of $L$. Given any function $\chi:H\to R$, its root space is the $H$-submodule of $L$ consisting of those $v$ such that for each $h\in H$ there is a natural number $n$ with $(\operatorname{ad}(h)-\chi(h)I)^n v=0$. Here $\operatorname{ad}(h)v=[h,v]$ and $I$ is the identity operator on $L$. The addition, zero and $R$-scalar multiplication are inherited from $L$, and $H$ acts by the bracket. No linearity or nonvanishing condition is imposed on $\chi$.

## Idea

An eigenvector is killed after one subtraction of the eigenvalue. A vector farther along a Jordan chain may need several applications of the shifted operator. The root space tests this for every $h$, without requiring the same exponent for every $h$ or every vector.

Source: Mathlib, [`LieAlgebra.rootSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Weights/Cartan.lean#L45 "LieAlgebra.rootSpace").

## Statements

- [Generalised root spaces for a nilpotent subalgebra](statement.md)
- [Elements of a nonzero root space act nilpotently](elements-of-a-nonzero-root-space-act-nilpotently.md) — This gives a consequence of belonging to the main card’s root space under finite-dimensional splitting hypotheses.
- [The roots belonging to a Lie ideal](the-roots-belonging-to-a-lie-ideal.md) — This selects roots by containment of the whole root space, not just one vector.
- [Restricting the Killing form to a subalgebra gives the ambient trace form](restricting-the-killing-form-to-a-subalgebra-giv.md) — This identifies the form on a subalgebra used to study its weights on the ambient algebra.
- [Doubling a nonzero root gives a zero root space](doubling-a-nonzero-root-gives-a-zero-root-space.md) — This rules out a second root space at twice a nonzero weight in the split Killing-form setting.
