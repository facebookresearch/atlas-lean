# The fundamental theorem of symmetric polynomials

Let $R$ be a commutative ring with identity and let $S$ be a finite set of size $n$.
Write $e_j$ for the $j$th elementary symmetric polynomial in the variables $(X_i)_{i\in S}$.
Substitution gives an isomorphism of $R$-algebras

$$
R[T_1,\ldots,T_n]\ \xrightarrow{\ \sim\ }\ R[X_i:i\in S]^{\operatorname{Sym}(S)},
\qquad T_j\longmapsto e_j\quad(1\leq j\leq n).
$$

The target consists of the polynomials fixed by every permutation of $S$. Thus every
symmetric polynomial has exactly one expression $Q(e_1,\ldots,e_n)$ with
$Q\in R[T_1,\ldots,T_n]$. For $n=0$ both algebras consist of constants.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Theorem 5.36 and Remark 5.37(b), pp. 78–79.
- Keith Conrad, [*Symmetric Polynomials*](https://kconrad.math.uconn.edu/blurbs/galoistheory/symmfunction.pdf), PDF of August 22, 2023, Theorems 1.5 and 4.1, pp. 1 and 11 (field coefficients).
- Pinned formal statement: [MvPolynomial.esymmAlgEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Symmetric/FundamentalTheorem.lean#L340 "MvPolynomial.esymmAlgEquiv").
