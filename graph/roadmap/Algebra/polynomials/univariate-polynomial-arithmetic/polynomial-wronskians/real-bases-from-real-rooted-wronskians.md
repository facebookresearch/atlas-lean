# A real basis for a polynomial space with real-rooted Wronskian

Let $r\geq 1$ be an integer and let $V\subseteq\mathbb C[x]$ be a complex vector subspace of dimension $r+1$. Choose a basis $f_0,\ldots,f_r$ of $V$ and take the Wronskian

$$
W(x)=\det\bigl(f_i^{(j)}(x)\bigr)_{0\leq i,j\leq r},
$$

where column $j$ uses the $j$-th ordinary derivative. The Wronskian of a basis is nonzero and a change of basis multiplies it by a nonzero scalar. Thus dividing $W$ by its leading coefficient gives a monic polynomial $\operatorname{Wr}_V$ independent of the chosen basis.

If every complex root of $\operatorname{Wr}_V$ lies in $\mathbb R$, then there exist $r+1$ polynomials in $\mathbb R[x]$ that form a basis of $V$ over $\mathbb C$. The roots need not be distinct. It is the space that admits such a basis, not necessarily the basis used to compute $W$.

## Depends on

- [Polynomials in one variable over a semiring](../polynomial-ring.md), here with real or complex coefficients, and [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md), here over $\mathbb C$.
- [Submodule](../../../modules/submodule.md), here a complex subspace of $\mathbb C[x]$, and [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md), for the hypothesis $\dim V=r+1$.
- [Wronskian of a finite family of polynomials](polynomial-wronskian.md) gives the determinant before monic normalization; Mukhin, Tarasov and Varchenko, §1.1 (v2, pp. 1–2), define the normalized polynomial of the subspace and what it means for the subspace to be real.
- [Real-rooted polynomials](../../../zeros-of-polynomials/real-rooted-polynomials/is-real-rooted.md), applied to $\operatorname{Wr}_V$.

## Proof depends on

- The fundamental differential operator of a polynomial space has rational-function coefficients, and their reality characterizes the existence of a real-coefficient basis (Mukhin, Tarasov and Varchenko, §1.1, v2, pp. 1–2).
- [Hermitian matrices have real-rooted characteristic polynomials](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/largest-and-smallest-eigenvalues/charpoly-is-real-rooted.md) gives the real-spectrum property used for the symmetric Gaudin operators; Corollaries 3.3 and 3.5 and §3.5 (v2, pp. 10–11) relate their joint eigenvalues to the coefficients of the fundamental operators in the generic case.
- The fixed-exponent count in §1.4 and Theorem 1.4 (v2, p. 4) supply the simple-root case, Theorem 1.3; §1.3 (p. 3) uses finiteness of the Wronski map and passage to a limit to include repeated real roots.

## Expansion

Formalize Theorem 1.1 for a complex polynomial subspace using its monic Wronskian, including the case of repeated real roots.

## Sources

- E. Mukhin, V. Tarasov and A. Varchenko, [*The B. and M. Shapiro conjecture in real algebraic geometry and the Bethe ansatz*](https://doi.org/10.4007/annals.2009.170.863), *Annals of Mathematics* (2) **170** (2009), no. 2, 863–881. Locators for [arXiv:math/0512299v2](https://arxiv.org/pdf/math/0512299v2): §1.1 and Theorem 1.1, pp. 1–2; §1.3, p. 3 (multiple roots); §1.4, p. 4, and §§3.4–3.5, p. 11 (generic real roots).
