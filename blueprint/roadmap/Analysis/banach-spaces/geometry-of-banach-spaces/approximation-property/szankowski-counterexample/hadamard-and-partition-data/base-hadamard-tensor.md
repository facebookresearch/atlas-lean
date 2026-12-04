# The symmetric base Hadamard tensor

Let \(U_1\) have rows \((1,1,1,-1),(1,1,-1,1),(1,-1,1,1),(-1,1,1,1)\), and set \(A=U_1^{\otimes 4p}\). Then \(A\) is an \(m\times m\) symmetric sign matrix with \(AA^{\mathsf T}=mI\), and each row and column sums to \(\sqrt m\). Define \(W((i_1,i_2),(j_1,j_2))=A(i_1,j_2)A(i_2,j_1)\). It is a symmetric \(q\times q\) Hadamard matrix, and all row and column sums are \(\sqrt q\).

## Construction

Check the four rows of \(U_1\): their squared norms are four, distinct rows are orthogonal, and every row and column sums to two. Tensor products multiply these identities. The two crossed factors give the stated identities for \(W\). These are raw sign matrices; the unnormalized sum in the printed formula (5.6) is \(\sqrt q\).

## Depends on

- [Regular partitions from finite-field matrix graphs](finite-field-regular-partitions.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Base matrices and cross-coordinate W, printed p106; required row sums(2.3), printed p95.
