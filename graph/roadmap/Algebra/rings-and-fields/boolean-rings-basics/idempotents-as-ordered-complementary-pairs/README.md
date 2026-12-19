# Idempotents as ordered complementary pairs

Let $R$ be a commutative ring. Order its idempotents (elements $e$ with $e^2=e$) by $e\le f$ when $ef=e$. Consider pairs $(a,b)$ with $ab=0$ and $a+b=1$, ordered by the same rule on their first entries. The map $e\mapsto(e,1-e)$ is an order isomorphism from the idempotents to these pairs. Its inverse selects the first entry.

## Idea

The two equations for a pair serve different purposes. The sum forces $b=1-a$; substituting this in the product equation gives $a(1-a)=0$, hence $a^2=a$. No independent choice of complement remains.

Source: Mathlib, [`OrderIso.isIdempotentElemMulZeroAddOne`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Idempotent.lean#L149 "OrderIso.isIdempotentElemMulZeroAddOne").

## Statements

- [Idempotents as ordered complementary pairs](statement.md)
