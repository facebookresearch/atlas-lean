# Word reversal fixes each free generator

Let $R$ be a commutative semiring with identity, $X$ a set, and $\iota:X\to R\langle X\rangle$ the generator map of the free associative unital $R$-algebra. Equip that algebra with the involution $*$ that reverses words without changing their coefficients. For every letter $x\in X$,

$$\iota(x)^*=\iota(x).$$

The involution acts on the element of the algebra represented by the one-letter word; it does not send $x$ to a second, formally adjoined letter.

## Sources

- I. Klep and M. Schweighofer, [*Sums of hermitian squares and the BMV conjecture*](https://arxiv.org/pdf/0710.1074v1), arXiv:0710.1074v1 (4 October 2007), p. 2, paragraph immediately before Definition 1.3, for the two fixed generators of the real algebra considered there. The pinned theorem has an arbitrary generator set and commutative semiring of coefficients.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [FreeAlgebra.star_ι](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/Free.lean#L67 "FreeAlgebra.star_ι").
