# Partial fractions at a repeated pole by Taylor truncation

To find the partial fraction at $a$, first translate $a$ to zero. After removing the power of $t$ from the translated denominator, only the first few coefficients of the remaining regular quotient are needed. The last article computes these coefficients directly when the other factors are linear. The translation works over a field; the two formulas at zero are stated in Xin’s algebraically closed field setting.

- [Translation of the partial fraction belonging to a chosen factor](translation-of-a-chosen-fraction.md)
- [The numerator at zero from a truncated power series](truncating-the-regular-factor.md)
- [Computing the local numerator from the other linear factors](linear-factors-away-from-zero.md)

## Related results

- [Partial fraction decomposition over $\mathbb{C}$](../rat-func-partial-fractions-complex.md)
- [Partial fraction decomposition over $\mathbb{R}$](../rat-func-partial-fractions-real.md)
- [Partial fractions for two coprime monic denominators](https://github.com/facebookresearch/atlas-lean/blob/3add838d4497a5f4cf157e4dbb5f1496dfafbe25/graph/roadmap/Algebra/polynomials/partial-fraction-decomposition/two-coprime-denominators.md)
- [Uniqueness of partial fractions with two fixed denominators](https://github.com/facebookresearch/atlas-lean/blob/3add838d4497a5f4cf157e4dbb5f1496dfafbe25/graph/roadmap/Algebra/polynomials/partial-fraction-decomposition/uniqueness-for-two-denominators.md)
- [Uniqueness of the polynomial decomposition for coprime powers](https://github.com/facebookresearch/atlas-lean/blob/3add838d4497a5f4cf157e4dbb5f1496dfafbe25/graph/roadmap/Algebra/polynomials/partial-fraction-decomposition/unique-cleared-coprime-powers.md)

## Sources

- Guoce Xin, [*The Ring of Malcev-Neumann Series and the Residue Theorem*](https://arxiv.org/pdf/math/0405133v1), Ph.D. dissertation, Brandeis University, May 2004, §2-4, Lemma 2-4.9 (p. 79), Theorem 2-4.11 (pp. 80–81), and Corollary 2-4.15 (p. 83).
