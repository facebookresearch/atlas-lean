# Jordan block sizes and eigenvalue multiplicities of the unit-time map

Let $A$ be a complex square matrix and $T=\exp(A)$ the time-one map of $x'=Ax$. Each Jordan block of $A$ of size $s$ and eigenvalue $\alpha$ contributes one Jordan block of $T$ of size $s$ and eigenvalue $e^\alpha$. If several distinct eigenvalues of $A$ have the same exponential, their blocks are listed together at that eigenvalue of $T$; they do not merge into larger blocks.

In particular, for an eigenvalue $\nu$ of $T$, its algebraic multiplicity (multiplicity as a root of the characteristic polynomial) is the sum of the algebraic multiplicities of the distinct eigenvalues $\alpha$ of $A$ with $e^\alpha=\nu$. Its geometric multiplicity (dimension of its eigenspace) is the corresponding sum of geometric multiplicities. Thus the grouping is by differences in $2\pi i\mathbb Z$, not by equality of the generator eigenvalues.

## Depends on

- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md): specifies the matrix exponential used for the unit-time map.
- [Jordan normal form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md): supplies the Jordan-block decomposition.
- [One-parameter group of complex matrices](is-one-parameter-group.md): the time-one matrix belongs to the exponential evolution.
- [Jordan block](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/jordan-block.md): size is the length of one Jordan chain, not the total dimension belonging to its eigenvalue.
- [Eigenspace of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md): the geometric multiplicity counts linearly independent eigenvectors.
- [Characteristic polynomial of an operator](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md): the algebraic multiplicity counts roots with multiplicity.

## Proof depends on

- [Intertwining passes to the exponential](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/exp-mul-eq-mul-exp-of-mul-eq.md): similarity passes to the exponential; its series acts block by block on a block diagonal matrix.
- [Exponential of a nilpotent matrix](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/matrix-exp-eq-sum-of-is-nilpotent.md): $N^s=0$, hence $\exp(N)=I+N+\cdots+N^{s-1}/(s-1)!$.
- [Falling factorial in terms of signed Stirling numbers](../../../Combinatorics/stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-first-kind/desc-pochhammer-eq-sum-signed-stirling-f.md): the signed coefficients of the falling factorials specify the triangular chain change in the source proof. In the factorial-scaled monomial basis of polynomials of degree less than $s$, differentiation has matrix $N$, and its exponential translates a polynomial by one. The difference of the normalized falling factorial of degree $k$ at $x+1$ and $x$ is the normalized falling factorial of degree $k-1$ for $k\ge1$. These basis elements therefore form a single chain for $\exp(N)-I$. Multiplying by the nonzero scalar $e^\alpha$ does not change its length.

## Related topics

- [Determinant of the matrix exponential](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/matrix-det-exp-eq-exp-trace.md): its discussion of real matrix logarithms proves preservation of the length of a single Jordan chain by factoring $\exp(N)-I$ as $N$ times an invertible polynomial in $N$. The time-one result also groups the blocks of distinct complex eigenvalues with the same exponential and gives both multiplicity sums.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=75), author-hosted AMS preliminary edition, GSM 140, §3.1, **Jordan structure and multiplicity assertion** of Lemma 3.3, printed p. 64, with (3.14)–(3.19), pp. 61–63. Verification of the signed Stirling coefficient recurrence of the chain change is posed as an exercise in Problem 3.6, p. 66.
- Pinned Mathlib: [exponentiation of unequal diagonal blocks](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Algebra/MatrixExponential.lean#L85-L92) and [equality of complex exponentials](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L189-L196). Neither alone counts the Jordan blocks of the time-one map.
