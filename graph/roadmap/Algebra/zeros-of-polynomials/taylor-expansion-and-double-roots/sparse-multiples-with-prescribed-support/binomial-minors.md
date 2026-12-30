# Maximal minors of the binomial coefficient matrix for multiplication by $(X+1)^k$

Let $1\le k\le n$ be integers and put $m=n-k$. Let $B$ be the $n\times m$ integer matrix whose column $s$ lists the coefficients of $X^s(X+1)^k$ in ascending order of degree. Thus for $0\le i<n$ and $0\le s<m$ its entry is $B_{i,s}=\binom{k}{i-s}$, with the binomial coefficient zero when $i-s<0$ or $i-s>k$.

For any $k$ row indices $0\le j_0<\cdots<j_{k-1}<n$, let $A$ be the square matrix left after deleting those rows of $B$, with the other rows in their original order. Then

$$
\left(\prod_{r=0}^{k-1} r!\right)\det A
=\prod_{0\le a<b<k}(j_b-j_a).
$$

An empty product is $1$. When $n=k$, $A$ is the empty matrix and $\det A=1$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for coefficient vectors.
- [Entries of the infinite Pascal matrix](../../../../Combinatorics/riordan-arrays-transforms/riordan-arrays/pascal-matrix/pascal-entry.md), for binomial coefficients with nonnegative indices.
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the signed determinant over $\mathbb Z$.

## Proof depends on

- [Hasse derivatives and Taylor expansion](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/README.md), for the coefficients of a translated polynomial.
- [The Hasse derivative of a monomial](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/monomials.md), for the order-$r$ Hasse derivative of $X^{j_a}$.
- [Rows of successive powers](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/vandermonde-matrices/rows-of-successive-powers.md), for the Vandermonde matrix on the nodes $j_0,\ldots,j_{k-1}$.

## Expansion

- The complementary minor identity $\det A=\det\bigl(\binom{j_a}{r}\bigr)_{0\le a,r<k}$.
- The Vandermonde product for the factorial-scaled Pascal minor.

## Sources

- The determinant formula is derived here. The conventions for binomial coefficients, factorials and determinants are those of Mathlib: [`Nat.choose`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Basic.lean#L51), [`Nat.factorial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factorial/Basic.lean#L37) and [`Matrix.det`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L62).
- Used in the proof: the determinant of a Vandermonde matrix, Mathlib's [`Matrix.det_vandermonde`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Vandermonde.lean#L220).
