# The minus-one test for semireality

Let the addition on $R$ be a group operation, not necessarily commutative, and suppose $R$ also has a binary multiplication and a distinguished element $1$. Then $R$ is semireal if and only if the additive inverse of $1$ is not a sum of squares in $R$.

## Sources

- Christoph Schwarzweller, [*Formally Real Fields*](https://mizar.uwb.edu.pl/fm/2017-25/pdf25-4/realalg2.pdf), *Formalized Mathematics* 25 (2017), 249–259, §4, Definition 3, p. 252, for the minus-one condition in rings; the pinned equivalence does not require multiplication to be associative, unital or distributive.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [isSemireal_iff_not_isSumSq_neg_one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Semireal/Defs.lean#L46 "isSemireal_iff_not_isSumSq_neg_one").
