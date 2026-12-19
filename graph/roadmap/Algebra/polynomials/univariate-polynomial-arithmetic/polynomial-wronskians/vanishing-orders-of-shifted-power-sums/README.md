# Wronskian bounds for sums of shifted powers

In a sum of products of powers of $X$ and of a fixed linear polynomial $uX+v$, several low-degree coefficients can cancel. In characteristic zero, when both $u$ and $v$ are nonzero, a Wronskian bounds how far this cancellation can go without the sum vanishing identically. The estimate for the determinant has stronger hypotheses than the resulting estimate for the sum.

- [A polynomial basis with distinct least exponents](distinct-least-exponents.md)
- [The first nonzero coefficient of a polynomial Wronskian](first-wronskian-coefficient.md)
- [The ordinary Wronskian criterion for polynomials in characteristic zero](ordinary-wronskian-test.md)
- [Factoring the Wronskian of shifted powers](factoring-the-shifted-power-wronskian.md)
- [Order at zero of a Wronskian of shifted powers](upper-bound-for-the-shifted-power-wronskian.md)
- [How much cancellation can occur in a sum of shifted powers?](sum-order.md)

## Related results

- [Wronskian of a family of monomials](https://github.com/facebookresearch/atlas-lean/blob/7fd83945c53b3a77d0a0483a1e934fd63427c535/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/wronskian-of-a-family-of-monomials.md)
- [Lower bound on the order at zero of a polynomial Wronskian](wronskian-order-lower-bound.md)
- [Order at zero of an independent sum of shifted powers](independent-shifted-power-sum-order.md)

## Conventions for the ordinary Wronskian

The ordinary Wronskian uses one column per polynomial and successive ordinary derivatives down the column. This transposes the matrix in [the definition for a finite family](../polynomial-wronskian.md). A change of columns acts on the right. For two polynomials the determinant is $fg'-f'g$, as in `Polynomial.wronskian` in `Mathlib.RingTheory.Polynomial.Wronskian`.

- Arkadev Chattopadhyay, Bruno Grenet, Pascal Koiran, Natacha Portier and Yann Strozecki, [*Computing the multilinear factors of lacunary polynomials without heights*](https://doi.org/10.1016/j.jsc.2020.04.013), *Journal of Symbolic Computation* **104** (2021), 183–206. [Grenet’s publication entry](https://membres-ljk.imag.fr/Bruno.Grenet/research.html#CGKPS21) and [arXiv:1311.5694v2](https://arxiv.org/pdf/1311.5694v2), §2.1, Definition 2.2 and Proposition 2.3, p. 5, for the Wronskian convention (not read; unverified).
- Alin Bostan and Philippe Dumas, [*Wronskians and linear independence*](https://doi.org/10.4169/000298910X515785), *The American Mathematical Monthly* **117** (2010), no. 8, 722–727. For the formal series setting and column convention, the references in [arXiv:1301.6598v1](https://arxiv.org/pdf/1301.6598v1) are p. 1 for dependence and Theorem 2 and Lemmas 1–3, pp. 2–4, including Lemma 2 and equation (2) for the change of columns and Lemma 3 for distinct orders (not read; unverified).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Matrix.det_transpose`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L205) for the matrix convention and [`Matrix.det_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L140) for the determinant of a product. `Polynomial.iterate_derivative_sum` and `Polynomial.iterate_derivative_smul` in `Mathlib.Algebra.Polynomial.Derivative` give linearity over the coefficient field.

## Sources

- Arkadev Chattopadhyay, Bruno Grenet, Pascal Koiran, Natacha Portier and Yann Strozecki, [*Computing the multilinear factors of lacunary polynomials without heights*](https://doi.org/10.1016/j.jsc.2020.04.013), *Journal of Symbolic Computation* 104 (2021), 183–206. Locators in the authors’ [arXiv:1311.5694v2](https://arxiv.org/abs/1311.5694v2): §2.1, Theorem 2.1, p. 5, and Lemma 2.5, p. 6; proofs pp. 6–7 (not read; unverified).
