# The word-reversal involution

Let $R$ be a commutative semiring with identity and $X$ any set. Write $R\langle X\rangle$ for the free associative unital $R$-algebra on $X$, whose elements are finite $R$-linear combinations of words in $X$. Its **word-reversal involution** acts on a term with coefficient $r\in R$ by

$$(r\,x_1\cdots x_n)^*=r\,x_n\cdots x_1.$$

It extends by addition to the whole algebra. The empty word is the multiplicative identity and reverses to itself. For all $u,v\in R\langle X\rangle$ one has $(u+v)^*=u^*+v^*$, $(uv)^*=v^*u^*$ and $(u^*)^*=u$. No involution on $R$ or on the generator set is required.

## Sources

- I. Klep and M. Schweighofer, [*Sums of hermitian squares and the BMV conjecture*](https://arxiv.org/pdf/0710.1074v1), arXiv:0710.1074v1 (4 October 2007), p. 2, paragraph immediately before Definition 1.3, for reversal on the real free algebra in two noncommuting letters. The construction for any commutative semiring and any set of letters is the pinned instance.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [FreeAlgebra.instStarRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/Free.lean#L49 "FreeAlgebra.instStarRing").
