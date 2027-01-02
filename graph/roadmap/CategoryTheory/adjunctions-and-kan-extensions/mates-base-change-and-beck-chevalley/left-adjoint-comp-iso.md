# The comparison isomorphism for a composite of left adjoints

Let $C,D,E$ be categories with chosen [adjunctions](../adjunction.md)

$$
L:C\rightleftarrows D:R,\qquad M:D\rightleftarrows E:S,\qquad F:C\rightleftarrows E:G,
$$

where $L,M,F$ are the left adjoints. Write $H=M\circ L$ and $K=R\circ S$, with the composite adjunction $H\dashv K$. Let $e:K\cong G$ be a natural isomorphism.

The comparison is the natural isomorphism $a:H\cong F$ corresponding to $e^{-1}:G\cong K$ under the conjugation bijection between natural isomorphisms $H\cong F$ and $G\cong K$. Here conjugation means taking [mates](mates-under-adjunctions/statement.md) with identity functors on the other two sides of the square. The forward map of $a$ corresponds to the inverse map of $e$.

## Sources

- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`CategoryTheory.Adjunction.leftAdjointCompIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/CompositionIso.lean#L67-L78), with [the categories](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/CompositionIso.lean#L28-L34) and [the three adjunctions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/CompositionIso.lean#L55-L57). The conventions are those of [composition of adjunctions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/Basic.lean#L555-L566) and [conjugation of natural isomorphisms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/Mates.lean#L410-L422).
