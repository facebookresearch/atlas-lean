# Idempotent-complete category

A category $\mathcal C$ is **idempotent complete** if every idempotent endomorphism
$e:X\to X$, $e\circ e=e$, splits: there are an object $Y$ and maps
$i:Y\to X$, $r:X\to Y$ such that

$$
r\circ i=1_Y,\qquad i\circ r=e.
$$

No additive or abelian structure is part of this predicate.

## Sources

- Mathlib, [`CategoryTheory.IsIdempotentComplete`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Idempotents/Basic.lean#L53 "CategoryTheory.IsIdempotentComplete"),
  `Mathlib.CategoryTheory.Idempotents.Basic`.
