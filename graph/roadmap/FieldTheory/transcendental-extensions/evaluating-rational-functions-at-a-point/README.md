# Evaluating rational functions at a point

A fraction can have a denominator that vanishes at a point even though the rational function is regular there. Reduce the numerator and denominator first, then test the denominator. At a genuine pole, ordinary evaluation is undefined; the total evaluation used below returns zero. Its arithmetic laws are stated where both input functions are regular.

## Preparing a rational function for evaluation

- [The normalized numerator and denominator are coprime](coprime-representatives.md)
- [The reduced denominator divides the original denominator](reducing-a-denominator.md)
- [Point evaluation using a reduced fraction](evaluation.md)
- [Evaluation of elements mapped through a polynomial ring](polynomial-specialization.md)

## Addition and multiplication

- [The reduced denominator of a sum divides the product of the denominators](denominator-of-a-sum.md)
- [Evaluation of a sum at a common regular point](evaluating-a-sum.md)
- [The reduced denominator of a product divides the product of the denominators](denominator-of-a-product.md)
- [Evaluation of a product at a common regular point](evaluating-a-product.md)

## Related results

- [The extension degree given by a reduced rational function](https://github.com/facebookresearch/atlas-lean/blob/26335d3676db5d338a305b7cf88c69d9c0fad60d/graph/roadmap/FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md)
- [The degree valuation at infinity](https://github.com/facebookresearch/atlas-lean/blob/3c5a878b7e7c4faab033d268b581a766df67d424/graph/roadmap/RingTheory/valuation-rings/valuation-at-infinity-of-a-rational-function/degree-valuation.md)
- [Partial fractions for two coprime monic denominators](https://github.com/facebookresearch/atlas-lean/blob/3add838d4497a5f4cf157e4dbb5f1496dfafbe25/graph/roadmap/Algebra/polynomials/partial-fraction-decomposition/two-coprime-denominators.md)

## Sources

- A. Gathmann, [*Commutative Algebra*](https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf), TU Kaiserslautern, 2013/14, Remark 6.1(b), p. 51, for fractions regular at a point; the universal property of localization is posed as an exercise in Exercise 6.12, p. 55.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), proof of Lemma 9.24, p. 118, for coprime polynomial representatives.
