# The ordinary Wronskian criterion for polynomials in characteristic zero

Let $K$ be a field of characteristic zero and let $f_1,\ldots,f_\ell\in K[X]$ be a finite family. Write $f_j^{(i)}$ for the $i$th ordinary formal derivative, with $f_j^{(0)}=f_j$. Then

$$
\det\bigl(f_j^{(i)}\bigr)_{0\le i<\ell,\,1\le j\le\ell}\ne0
\quad\Longleftrightarrow\quad
f_1,\ldots,f_\ell\text{ are linearly independent over }K.
$$

For the empty family the determinant is $1$ and the family is independent.

## Depends on

- [Field](../../../../rings-and-fields/field.md), here with the natural map $\mathbb Z\to K$ injective.
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Wronskian of a finite family of polynomials](../polynomial-wronskian.md), with the matrix transposed so that rows index derivative orders.

## Proof depends on

- [Existence of the reduced row echelon form](../../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md), for a change of basis on the coefficient vectors, with columns ordered by increasing exponent.
- [Wronskian of a family of monomials](../wronskian-of-a-family-of-monomials.md), for the lowest nonzero terms after the basis change.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for comparing coefficients in the determinant.
- Bostan and Dumas, Lemma 2 and equation (2), for the determinant under a constant change of basis, and Lemma 3 for nonvanishing at distinct orders.

## Expansion

Separate the invertible change to polynomials with distinct least exponents from the calculation of the first nonzero Wronskian coefficient. The converse uses a constant linear relation among the columns.

## Sources

- Arkadev Chattopadhyay, Bruno Grenet, Pascal Koiran, Natacha Portier and Yann Strozecki, [*Computing the multilinear factors of lacunary polynomials without heights*](https://doi.org/10.1016/j.jsc.2020.04.013), *Journal of Symbolic Computation* **104** (2021), 183–206. [Grenet’s publication entry](https://membres-ljk.imag.fr/Bruno.Grenet/research.html#CGKPS21) links the article and the arXiv record. Locators in [arXiv:1311.5694v2](https://arxiv.org/pdf/1311.5694v2), §2.1, Definition 2.2 and Proposition 2.3, p. 5.
- Alin Bostan and Philippe Dumas, [*Wronskians and linear independence*](https://doi.org/10.4169/000298910X515785), *The American Mathematical Monthly* **117** (2010), no. 8, 722–727. In [arXiv:1301.6598v1](https://arxiv.org/pdf/1301.6598v1), Theorem 2 and Lemmas 1–3, pp. 2–4, give the formal power series argument, used here for polynomials. The dependent case is noted on p. 1.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Matrix.det_transpose`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L205) for the matrix convention and [`Matrix.det_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L140) for the determinant of a product.
