# Splitting an idempotent as a retract

Let $\mathcal C$ be an idempotent-complete category. For an object $X$ of $\mathcal C$, suppose that $p:X\to X$ satisfies $p\circ p=p$.

There exist an object $Y$ of $\mathcal C$ and morphisms $i:Y\to X$ and $r:X\to Y$ exhibiting $Y$ as a [retract of $X$](../../categories-and-functors/arrows-squares-and-graded-objects/retracts-of-objects/statement.md) with associated endomorphism $p$. That is,

$$
r\circ i=\operatorname{id}_Y,\qquad i\circ r=p.
$$

## Sources

- Mathlib, [`CategoryTheory.IsIdempotentComplete.idempotents_split`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Idempotents/Basic.lean#L56 "CategoryTheory.IsIdempotentComplete.idempotents_split").
