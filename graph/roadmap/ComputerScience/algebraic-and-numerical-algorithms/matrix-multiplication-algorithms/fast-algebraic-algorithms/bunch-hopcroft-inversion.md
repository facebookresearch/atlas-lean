# Bunch–Hopcroft inversion and LU via fast matrix multiplication

Bunch and Hopcroft show that every nonsingular $n \times n$ matrix has a permuted triangular factorization $PA = LU$ computable with $O(n^{\log_2 7})$ arithmetic operations using Strassen's fast matrix multiplication, and hence that its inverse can be computed within the same bound.

**Theorem (Bunch and Hopcroft, 1974).** There are constants $C_1, C_2$ such that the following holds over every field $F$, counting additions, subtractions, multiplications, divisions and tests for zero in $F$ as single operations. For every $n \ge 1$ and every nonsingular $A \in F^{n \times n}$, an algorithm computes, with at most $C_1 n^{\log_2 7}$ operations, a permutation matrix $P$, a unit lower triangular matrix $L$ and an upper triangular matrix $U$ with

$$
P A = L U ,
$$

and computes $A^{-1}$ with at most $C_2 n^{\log_2 7}$ operations. More generally, if two $N \times N$ matrices over $F$ can be multiplied with $O(N^{\alpha})$ operations for some $\alpha > 2$, then the same reduction computes such an $LUP$ decomposition and the inverse with $O(n^{\alpha})$ operations.

## Expansion

The algorithm (for $n$ a power of $2$, after padding) factors the left $n \times n/2$ half recursively: in general it factors an $m \times n$ matrix of full row rank $m \le n$ as $A = L U P$ with a column permutation. Split $A$ into top and bottom halves, factor the top half $B = L_1 U_1 P_1$, apply $P_1^{-1}$ to the columns of the bottom half, eliminate its first block using $U_1$ (one triangular inversion and a few multiplications), and factor the remaining Schur-complement block recursively. Triangular matrices are inverted recursively with $O(n^{\log_2 7})$ operations by $2 \times 2$ block inversion. The cost satisfies $T(n) \le 2T(n/2) + O(n^{\log_2 7})$, which solves to $O(n^{\log_2 7})$ since $\log_2 7 > 1$. Pivoting by column permutations guarantees that every pivot block used is nonsingular, because $A$ has full rank.

Transposing and moving the diagonal into the other factor turns this into the stated form $PA = LU$. Inversion follows as $A^{-1} = U^{-1} L^{-1} P$: two triangular inversions and one multiplication.

Key unstated prerequisites needed before this node is ready for formalization:

- Strassen's algorithm: two $n \times n$ matrices over a field are multiplied with $O(n^{\log_2 7})$ field operations.
- Block elimination and the Schur complement, with a column permutation chosen so that the pivot block is nonsingular.
- Recursive inversion of triangular matrices by $2 \times 2$ block formulas.
- Solution of the recurrence $T(n) = 2T(n/2) + O(n^{\alpha})$ with $\alpha > 1$ as $O(n^{\alpha})$.

## Depends on

None.

## Proof depends on

- [Strassen's 1969 bound on the matrix multiplication exponent](../../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/strassen1969-upper.md)
- [Gaussian elimination as a product of row operations](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-gauss-elimination-op-list.md)

## Sources

- J. R. Bunch and J. E. Hopcroft, "Triangular factorization and inversion by fast matrix multiplication", Mathematics of Computation 28(125) (1974), 231–236, [https://doi.org/10.1090/s0025-5718-1974-0331751-8](https://doi.org/10.1090/s0025-5718-1974-0331751-8) (main result, as stated in the abstract: triangular factorization of a permutation of any nonsingular matrix in fewer than $C_1 n^{\log_2 7}$ operations and inversion in fewer than $C_2 n^{\log_2 7}$ operations).
