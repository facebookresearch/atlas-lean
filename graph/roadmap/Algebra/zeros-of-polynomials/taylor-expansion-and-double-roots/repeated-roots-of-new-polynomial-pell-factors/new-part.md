# Factors appearing for the first time in a Pell solution

Fix a nonconstant nonsquare $D\in\mathbb C[t]$ admitting a fundamental solution $(u,v)$ of $u^2-Dv^2=1$, with $v\ne0$ of least possible degree. Let $v_n$ be the second coordinate of its $n$-th power. The **new part** $v_n^{\mathrm{new}}$ consists of those linear factors of $v_n$ that divide none of $v_1,\ldots,v_{n-1}$, with their full multiplicities in $v_n$. The remaining factors are old. At the first index there are no old factors: take $v_1^{\mathrm{new}}=v$.

This description by roots determines a product up to a nonzero complex scalar; the factorization by primitive roots of unity supplies the normalization at indices $n>1$. It is not the squarefree product of the new factors.

## Depends on

- [The polynomial Pell sequence from a fundamental solution](solution-sequence.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None; this is a definition.

## Sources

- Nikoleta Kalaydzhieva, [*Properties of solutions to Pell’s equation over the polynomial ring*](https://arxiv.org/pdf/2101.12180v1), Proc. Amer. Math. Soc. 150 (2022), 3771–3785; arXiv:2101.12180v1, introduction, p. 2; §1, (3)–(4), p. 5, and the identification of the new part at the end of §1, p. 7.
- Nikoleta Kalaydzhieva, [*Properties of solutions to Pell’s equation over the polynomial ring*](https://arxiv.org/pdf/2101.12180v1), arXiv:2101.12180v1 (2021), introduction, p. 2 (multiplicities in the split into old and new factors); §1, final paragraph, p. 7 (normalization for $n>1$); §2.2, proof of Theorem 2.3, p. 8 ($v_1^{\mathrm{new}}=v$), and the paragraph after the proof of Corollary 2.4, p. 9 (exact multiplicity for $n>1$).
