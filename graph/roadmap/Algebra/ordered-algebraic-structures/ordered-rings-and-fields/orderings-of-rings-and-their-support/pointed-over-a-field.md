# A proper preordering of a field has zero support

Let $F$ be a field and let $P$ be a subsemiring containing all squares in $F$ and excluding $-1$. Then $P$ is **pointed**: if both $x$ and $-x$ belong to $P$, then $x=0$. Equivalently, $P\cap(-P)=\{0\}$. Neither maximality of $P$ among proper preorderings nor a chosen order on $F$ is assumed.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), arXiv:2205.04211v1 (May 2022), Definition 1.2.1 p. 7 and Proposition 1.2.7 p. 8, for proper preorderings and their zero support over fields.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Subsemiring.IsPreordering.isPointed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Ordering/Basic.lean#L88 "Subsemiring.IsPreordering.isPointed").
