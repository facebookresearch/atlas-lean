# Commuting idempotents with nilpotent difference are equal

Let $R$ be an associative ring with identity, and let $e,d\in R$ satisfy $e^2=e$, $d^2=d$, and $ed=de$. If $e-d$ is nilpotent, then $e=d$. It is these two elements that must commute; the ambient ring need not be commutative.

## Sources

- The Stacks Project, [second proof of Lemma 10.32.6 (Tag 00J9)](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L6330-L6383), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, for equality from a nilpotent difference in the commutative case (lines 6366–6382). The pinned theorem only requires the two idempotents to commute.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [eq_of_isNilpotent_sub_of_isIdempotentElem_of_commute](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean#L334 "eq_of_isNilpotent_sub_of_isIdempotentElem_of_commute").
