# Rank-two reduction modulo elementary matrices

For a Dedekind domain $A$, $n\ge3$ and $g\in SL_n(A)$, there are $e_L,e_R\in E_n(A)$ and $h\in SL_2(A)$ with $g=e_L\operatorname{diag}(h,I_{n-2})e_R$.

## Proof sketch

The last column of $g$ is unimodular, as its inverse supplies a linear combination equal to $1$. Left elementary transitivity makes this column the last basis vector. Right elementary operations then remove the other entries of the last row, leaving a block $\operatorname{diag}(h',1)$. Its determinant is $1$, so $h'$ lies in $SL_{n-1}(A)$. Repeat inside the block until rank two. The left and right products stay elementary; normality of $E_n(A)$ is not assumed.

## Depends on

- [Finite elementary matrix subgroup](../../../../GroupTheory/linear-groups/general-linear-groups/matrix-group-foundations/finite-elementary-matrix-subgroup.md)
- [Finite special-linear matrix group](../../../../GroupTheory/linear-groups/general-linear-groups/matrix-group-foundations/finite-special-linear-matrix-group.md)

## Proof depends on

- [Elementary transitivity on Dedekind unimodular vectors](dedekind-elementary-unimodular-transitivity.md)
- [Determinant of an upper block-triangular matrix](../../../../LinearAlgebra/determinants-and-matrix-identities/schur-complements/block-matrix-determinants/upper-block-triangular-determinant.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Theorem 7.5(b), unit ideal and n=3 stable-range bound, printed p.106; direct double-coset reduction.
