# Uniqueness of the idempotent lift from a commutative ring

Let $R$ be a commutative ring with identity, let $S$ be an associative unital ring, and let $f:R\to S$ preserve addition, multiplication and identity. Suppose every element of $\ker f$ is nilpotent. For each idempotent $b\in f(R)$ there is exactly one idempotent $e\in R$ with $f(e)=b$. The ring $S$ need not be commutative.

## Sources

- Altman and Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (3.28), p. 14, solution p. 170, for a quotient of a commutative ring by an ideal contained in its nilradical. The pinned version is stated for idempotents in the image of a possibly nonsurjective map.
- The Stacks Project, [second proof of Lemma 10.32.6 (Tag 00J9)](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L6330-L6383), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, for the existence and uniqueness assertions in the commutative quotient case.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [existsUnique_isIdempotentElem_eq_of_ker_isNilpotent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean#L374 "existsUnique_isIdempotentElem_eq_of_ker_isNilpotent").
