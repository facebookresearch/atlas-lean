# Polynomial functions over finite fields

Whether a univariate polynomial permutes a finite field is a question about its values. This topic treats evaluation itself: which value tables come from polynomials and how a separate bound in each variable singles out a representative on the full finite-field grid.

## Reduced polynomials and point indicators

- [Polynomials reduced in each variable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Polynomial.lean#L156 "MvPolynomial.R")
- [The point-indicator polynomial on a finite grid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Polynomial.lean#L62 "MvPolynomial.indicator")
- [An indicator polynomial takes value one at its chosen point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Polynomial.lean#L69 "MvPolynomial.eval_indicator_apply_eq_one")
- [An indicator polynomial vanishes at the other field points](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Polynomial.lean#L105 "MvPolynomial.eval_indicator_apply_eq_zero")
- [Individual degree bounds for a point-indicator polynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Polynomial.lean#L75 "MvPolynomial.degrees_indicator")

## Representing value tables

- [Dimension of the reduced polynomial space over a finite field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Polynomial.lean#L206 "MvPolynomial.finrank_R")
- [Low-degree extensions with individual degree |H| - 1](../../../../../InformationTheory/error-correcting-codes/local-testing-and-decoding/reed-muller-codes-and-local-decoding/low-degree-extension-individual-degree.md)
- [A reduced polynomial vanishing on the whole field grid is zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Polynomial.lean#L220 "MvPolynomial.eq_zero_of_eval_eq_zero")

## Related articles

- [Permutation polynomial over a finite field](../is-permutation-polynomial.md)
- [Every element of a field with $q$ elements satisfies $a^q = a$](../../../structure-of-finite-fields/every-element-is-a-root-of-x-pow-q-sub-x.md)

## Sources

- Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt, [*On Zeros of a Polynomial in a Finite Grid*](https://arxiv.org/pdf/1508.06020v1), arXiv:1508.06020v1 (2015), §5, p. 12, evaluation on the full finite-field grid.
- Ashwin Guha and Ambedkar Dukkipati, [*An Algorithmic Characterization of Polynomial Functions over $\mathbb Z_{p^n}$*](https://arxiv.org/pdf/1203.1122v1), arXiv:1203.1122v1 (2012), §1, p. 1, for functions in one variable.
