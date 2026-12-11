# A polynomial correction for a nilpotent idempotency defect

Let $R$ be an associative ring with identity, $x\in R$, and $n\in\mathbb N$. If $(x-x^2)^n=0$, then the element

$$1-(1-x^n)^n$$

is idempotent in $R$. No commutativity of $R$ or invertibility of an integer in $R$ is required.

## Sources

- The Stacks Project, [the noncommutative idempotent correction lemma](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L6385-L6399), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, for existence of an integral polynomial correction when the defect is nilpotent. The displayed closed formula is the pinned Mathlib result, not the formula used in the Stacks proof.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [isIdempotentElem_one_sub_one_sub_pow_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean#L191 "isIdempotentElem_one_sub_one_sub_pow_pow").
