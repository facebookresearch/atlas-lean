# The root-system base recovers the Lie basis matrix

Let $L$ be a finite-dimensional Lie algebra over a field of characteristic zero. Fix [Lie basis data](statement.md) for a subalgebra $H$, enumerated by a finite index set $I$, with integer matrix $A$. Assume the Killing form of $L$ is nondegenerate and the adjoint operator $v\mapsto[h,v]$ is triangularizable over the field for every $h\in H$. The data give a base of simple roots and a bijection from $I$ to that base. Its Cartan matrix equals $A$ with both rows and columns reindexed by this bijection.

Source: Mathlib, [`LieAlgebra.Basis.cartanMatrix_base_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Basis/Base.lean#L119 "LieAlgebra.Basis.cartanMatrix_base_eq").
