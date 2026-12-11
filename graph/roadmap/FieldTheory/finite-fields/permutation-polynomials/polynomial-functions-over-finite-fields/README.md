# Polynomial functions over finite fields

Whether a univariate polynomial permutes a finite field is a question about its values. This topic treats evaluation itself: which value tables come from polynomials and how a separate bound in each variable singles out a representative on the full finite-field grid.

## Reduced polynomials and point indicators

- [Polynomials reduced in each variable](reduced-polynomials.md)
- [The point-indicator polynomial on a finite grid](point-polynomial.md)
- [An indicator polynomial takes value one at its chosen point](at-the-chosen-point.md)
- [An indicator polynomial vanishes at the other field points](away-from-the-chosen-point.md)
- [Individual degree bounds for a point-indicator polynomial](indicator-degrees.md)

## Representing value tables

- [Dimension of the reduced polynomial space over a finite field](dimension.md)
- [Low-degree extensions with individual degree |H| - 1](../../../../InformationTheory/error-correcting-codes/reed-muller-codes-and-local-decoding/low-degree-extension-individual-degree.md)
- [A reduced polynomial vanishing on the whole field grid is zero](vanishing-test.md)

## Related articles

- [Permutation polynomial over a finite field](../is-permutation-polynomial.md)
- [Lagrange interpolation over a field](https://github.com/facebookresearch/atlas-lean/blob/2927f7ac04e896c75318a8f8ec0f34e4b10d1f75/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md)
- [Every element of a field with $q$ elements satisfies $a^q = a$](https://github.com/facebookresearch/atlas-lean/blob/c18cb45396115c525de76feb810243cbc235d8e4/graph/roadmap/FieldTheory/finite-fields/structure-of-finite-fields/every-element-is-a-root-of-x-pow-q-sub-x.md)

## Sources

- Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt, [*On Zeros of a Polynomial in a Finite Grid*](https://arxiv.org/pdf/1508.06020v1), arXiv:1508.06020v1 (2015), §5, p. 12, evaluation on the full finite-field grid.
- Ashwin Guha and Ambedkar Dukkipati, [*An Algorithmic Characterization of Polynomial Functions over $\mathbb Z_{p^n}$*](https://arxiv.org/pdf/1203.1122v1), arXiv:1203.1122v1 (2012), §1, p. 1, for functions in one variable.
