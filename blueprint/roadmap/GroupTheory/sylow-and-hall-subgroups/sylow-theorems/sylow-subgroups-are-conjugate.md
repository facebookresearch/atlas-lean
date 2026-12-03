# Sylow p-subgroups are conjugate

Let $G$ be a group and $p$ a prime, and suppose that $G$ has only finitely many [Sylow $p$-subgroups](sylow-subgroup.md) (maximal $p$-subgroups); every finite group satisfies this. Then any two Sylow $p$-subgroups $P$ and $Q$ of $G$ are conjugate: there is $g \in G$ with $gPg^{-1} = Q$. Equivalently, the action of $G$ by conjugation on the set of its Sylow $p$-subgroups is transitive.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Theorem 5.6(a) (Sylow II), p. 79, with the proof on p. 80 (for finite $G$; the general form follows the Mathlib declaration below).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Sylow.isPretransitive_of_finite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Sylow.lean#L347 "Sylow.isPretransitive_of_finite").
