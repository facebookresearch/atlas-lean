# Order at zero of a Wronskian of shifted powers

Let $K$ be a field of characteristic zero, let $u,v\in K$ with $uv\ne0$, and let $\ell\ge1$. For $1\le j\le\ell$ take integers $\alpha_j,\beta_j\ge\ell$ and put

$$f_j(X)=X^{\alpha_j}(uX+v)^{\beta_j}\in K[X].$$

Suppose $f_1,\ldots,f_\ell$ are linearly independent over $K$. Their Wronskian is the determinant $W=\det(f_j^{(i)})_{0\le i<\ell,\,1\le j\le\ell}$, with ordinary formal derivatives in the rows, starting with derivative order zero. Then $W\ne0$ and

$$\operatorname{ord}_0(W)\le\sum_{j=1}^{\ell}\alpha_j.$$

For a nonzero polynomial $F$, $\operatorname{ord}_0(F)$ denotes the largest nonnegative integer $r$ for which $X^r$ divides $F$.

## Depends on

- [Field](../../../../rings-and-fields/field.md), here with the natural map $\mathbb Z\to K$ injective.
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Wronskian of a finite family of polynomials](../polynomial-wronskian.md), with the matrix transposed so that rows index derivative orders.

## Proof depends on

- [The ordinary Wronskian criterion for polynomials in characteristic zero](ordinary-wronskian-criterion-in-characteristic-zero.md)
- [Factoring the Wronskian of shifted powers](factoring-the-shifted-power-wronskian.md)
- For nonzero polynomials, order at zero is additive under multiplication and at most the degree. A nonzero constant term gives order zero.

## Related results

- [Wronskian of a family of monomials](../wronskian-of-a-family-of-monomials.md)
- [An independent family of formal power series has a nonzero generalized Wronskian](../../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/generalized-wronskians-of-formal-power-series/independence-gives-a-nonzero-wronskian.md), for a criterion with a choice of mixed derivatives.

## Sources

- Arkadev Chattopadhyay, Bruno Grenet, Pascal Koiran, Natacha Portier and Yann Strozecki, [*Computing the multilinear factors of lacunary polynomials without heights*](https://doi.org/10.1016/j.jsc.2020.04.013), *Journal of Symbolic Computation* **104** (2021), 183–206. [Grenet’s publication entry](https://membres-ljk.imag.fr/Bruno.Grenet/research.html#CGKPS21) links the article and the arXiv record. Locators in [arXiv:1311.5694v2](https://arxiv.org/pdf/1311.5694v2), §2.1, Definition 2.2 and Proposition 2.3, p. 5, and Lemma 2.5 with its proof, p. 6.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Polynomial.X_pow_dvd_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L48) for divisibility by powers of $X$, [`Polynomial.natTrailingDegree_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/TrailingDegree.lean#L346), [`Polynomial.natTrailingDegree_X_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/TrailingDegree.lean#L375), [`Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/TrailingDegree.lean#L444) and [`Polynomial.natTrailingDegree_le_natDegree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/TrailingDegree.lean#L278) for the order calculations.
