# Word reversal in a free associative algebra

Let $R$ be a commutative semiring with identity and $X$ a set of letters. In $R\langle X\rangle$, the free unital associative algebra, reverse every word and leave its scalar coefficient unchanged, extending by addition. The empty word remains the unit, reversing a concatenation reverses the order of its two factors, and applying reversal twice fixes every polynomial. This construction does not assume a separate involution of $R$ or a pairing of the letters.

## Idea

Multiplication concatenates words, so reading the product backwards reads the second word before the first. Keeping coefficients and generators fixed therefore defines a homomorphism into the algebra with opposite multiplication, not usually an endomorphism preserving the original multiplication.

## Statements

- [The word-reversal involution](reversal.md)
- [Word reversal fixes each free generator](fixed-letters.md) — checks the action on the generating letters.
- [Word reversal fixes the image of the coefficient semiring](fixed-coefficients.md) — distinguishes reversal from conjugation of coefficients.
- [Word reversal identifies a free algebra with its opposite](opposite-algebra.md) — packages the product-reversing operation as an algebra isomorphism.

## Sources

- I. Klep and M. Schweighofer, [*Sums of hermitian squares and the BMV conjecture*](https://arxiv.org/pdf/0710.1074v1), arXiv:0710.1074v1 (4 October 2007), p. 2, paragraph immediately before Definition 1.3, for the real two-generator example of this involution.
