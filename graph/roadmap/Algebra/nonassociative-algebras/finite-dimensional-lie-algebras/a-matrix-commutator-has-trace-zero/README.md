# A matrix commutator has trace zero

Let $R$ be a commutative ring and $I$ a finite index set, possibly empty. For any two $I$-by-$I$ matrices $A,B$ over $R$, the trace of their Lie bracket $AB-BA$ is zero. Here the trace is the sum of the diagonal entries.

## Idea

In the trace of $AB$, the pair of indices $(i,j)$ contributes $A_{ij}B_{ji}$. In the trace of $BA$ the same term occurs with the indices interchanged. The matrices can differ even though the two diagonal sums agree.

Source: Mathlib, [`LieAlgebra.matrix_trace_commutator_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Classical.lean#L79 "LieAlgebra.matrix_trace_commutator_zero").

## Statements

- [A matrix commutator has trace zero](statement.md)
- [Conjugating a matrix in its Lie algebra](conjugating-a-matrix-in-its-lie-algebra.md) — This gives the change-of-basis operation on the matrices whose bracket appears in the trace calculation.
