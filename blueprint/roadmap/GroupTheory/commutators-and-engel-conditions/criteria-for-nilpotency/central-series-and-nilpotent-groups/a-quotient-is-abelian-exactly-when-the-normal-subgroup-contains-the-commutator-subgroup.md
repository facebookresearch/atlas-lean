# A quotient is abelian exactly when the normal subgroup contains the commutator subgroup

Let $G$ be a group and $N$ a normal subgroup of $G$. Then $G/N$ is abelian if and only if $[G, G] \le N$. So $[G, G]$ is the smallest normal subgroup of $G$ with abelian quotient.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Proposition 6.9, p. 92.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Subgroup.Normal.quotient_commutative_iff_commutator_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Commutator/Basic.lean#L562 "Subgroup.Normal.quotient_commutative_iff_commutator_le").
