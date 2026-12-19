# The Lie algebra equivalence from matching basis matrices

Let $L_1,L_2$ be finite-dimensional simple Lie algebras over the same field of characteristic zero. Give each a subalgebra with [Lie basis data](statement.md), with finite index sets $I_1,I_2$ and integer matrices $A_1,A_2$. Given a bijection $e:I_1\to I_2$ with $(A_2)_{e(i),e(j)}=(A_1)_{ij}$ for all $i,j$, the comparison constructs a linear isomorphism $L_1\to L_2$ preserving Lie brackets. The bases need not have the same index type.

Source: Mathlib, [`LieAlgebra.Basis.equivOfReindex`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Basis/Prod.lean#L306 "LieAlgebra.Basis.equivOfReindex").
