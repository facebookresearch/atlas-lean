# The number of Sylow p-subgroups is the index of the normalizer of one of them

Let $G$ be a group and $p$ a prime such that $G$ has only finitely many [Sylow $p$-subgroups](sylow-subgroup.md), and let $P$ be a Sylow $p$-subgroup of $G$. Then the number $n_p$ of Sylow $p$-subgroups of $G$ equals the index $[G : N_G(P)]$ of the normalizer $N_G(P) = \{g \in G : gPg^{-1} = P\}$.

**Remark (not part of the linked statement).** Since there is at least one Sylow $p$-subgroup, $n_p \ge 1$; hence this index is nonzero and therefore finite under the convention that an infinite index has value $0$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, proof of Theorem 5.6(b), p. 80 ($s_p = (G : N_G(P))$, for finite $G$; the general form follows the Mathlib declaration below).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Sylow.card_eq_index_normalizer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Sylow.lean#L455 "Sylow.card_eq_index_normalizer").
