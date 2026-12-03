# The number of Sylow p-subgroups divides the index of a Sylow p-subgroup

Let $G$ be a group and $p$ a prime such that $G$ has only finitely many [Sylow $p$-subgroups](sylow-subgroup.md), and let $P$ be a Sylow $p$-subgroup of $G$. Then the number $n_p$ of Sylow $p$-subgroups of $G$ divides the index $[G : P]$. The index here follows the convention that a subgroup of infinite index has index $0$, which every natural number divides.

**Remark (not part of the linked statement).** For a finite group with $|G| = p^a m$ and $p \nmid m$, a Sylow $p$-subgroup has order $p^a$, so by Lagrange's theorem its index is $m$ and $n_p \mid m$ (Milne, Theorem 5.6(b)).

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Theorem 5.6(b) (Sylow II), p. 79 ($s_p \mid m$), with the proof on p. 80 (for finite $G$; the general form follows the Mathlib declaration below).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Sylow.card_dvd_index`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Sylow.lean#L459 "Sylow.card_dvd_index").
