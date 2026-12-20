# Factoring the Wronskian of shifted powers

Let $K$ be a field of characteristic zero, let $u,v\in K$ with $uv\ne0$, and set $L=uX+v$. Let $\ell\ge1$ be an integer. For $1\le j\le\ell$, take integers $\alpha_j,\beta_j\ge\ell$ such that the polynomials $f_j=X^{\alpha_j}L^{\beta_j}$ are linearly independent over $K$. Set $A=\sum_j\alpha_j$, $B=\sum_j\beta_j$ and $s=\binom{\ell}{2}$.

For $0\le i<\ell$ and $1\le j\le\ell$, define a matrix over $K[X]$ by

$$
M_{ij}=\sum_{t=0}^i\binom{i}{t}(\alpha_j)_t(\beta_j)_{i-t}u^{i-t}X^{i-t}L^t,
$$

where $(m)_k=\prod_{h=0}^{k-1}(m-h)$, $(m)_0=1$, and integer coefficients are viewed in $K$. With ordinary formal derivatives in the rows, starting at order zero, the Wronskian factors as

$$
\det\bigl(f_j^{(i)}\bigr)_{0\le i<\ell,\,1\le j\le\ell}
=X^{A-s}L^{B-s}\det M,
\qquad \det M\ne0,\qquad \deg(\det M)\le s.
$$

## Depends on

- [Field](../../../../rings-and-fields/field.md), here with the natural map $\mathbb Z\to K$ injective.
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Wronskian of a finite family of polynomials](../polynomial-wronskian.md), with the matrix transposed so that rows index derivative orders.

## Proof depends on

- [The ordinary Wronskian criterion for polynomials in characteristic zero](ordinary-wronskian-criterion-in-characteristic-zero.md)
- [Leibniz rule for iterated derivations](../../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/iterated-leibniz-rule/iterate-mul.md), for the derivative of a product.
- [Comparing repeated ordinary differentiation with a Hasse derivative](../../hasse-derivatives-and-taylor-expansion/iterated-ordinary-derivative.md)
- [The Hasse derivative of a monomial](../../hasse-derivatives-and-taylor-expansion/monomials.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for extracting the common column and row factors and bounding the degree of the remaining determinant.
- The chain rule for substitution of $uX+v$ and the degree bounds for polynomial products and sums.

## Sources

- Arkadev Chattopadhyay, Bruno Grenet, Pascal Koiran, Natacha Portier and Yann Strozecki, [*Computing the multilinear factors of lacunary polynomials without heights*](https://doi.org/10.1016/j.jsc.2020.04.013), *Journal of Symbolic Computation* **104** (2021), 183–206. [Grenet’s publication entry](https://membres-ljk.imag.fr/Bruno.Grenet/research.html#CGKPS21) links the article and the arXiv record. Locators in [arXiv:1311.5694v2](https://arxiv.org/pdf/1311.5694v2), §2.1, proof of Lemma 2.5, p. 6, for the row and column factors, the entries of $M$ and the nonzero determinant of bounded degree.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Polynomial.derivative_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Derivative.lean#L605) for composition, [`Matrix.det_mul_row`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L297) and [`Matrix.det_mul_column`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L308) for scaling, and [`Polynomial.degree_prod_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/BigOperators.lean#L146) and [`Polynomial.degree_sum_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L387) for the degree estimates.
