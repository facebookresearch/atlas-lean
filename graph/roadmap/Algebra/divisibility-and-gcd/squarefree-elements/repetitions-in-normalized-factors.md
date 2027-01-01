# Testing squarefreeness by repetitions in normalized factors

Let $M$ be a commutative monoid with zero and unique factorization, equipped with a normalization that chooses representatives up to unit factors. Let $x\in M$ be **nonzero**. Form the multiset of its normalized irreducible factors, retaining their multiplicities.

Then $x$ is squarefree if and only if no element occurs more than once in this multiset. The test compares the normalized factors, not the order in which the factors were written.

## Sources

- NIST, *Digital Library of Mathematical Functions*, release 1.2.8, [Eq. (27.2.1)](https://dlmf.nist.gov/27.2.E1), for prime-power factorization of positive integers. The general monoid criterion is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Squarefree/Basic.lean#L301 "UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors").
