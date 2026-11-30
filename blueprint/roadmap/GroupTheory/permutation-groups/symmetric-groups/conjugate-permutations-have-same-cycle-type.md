# Two permutations are conjugate if and only if they have the same cycle type

Let $X$ be a finite set and let $\sigma, \tau$ be permutations of $X$. Then $\sigma$ and $\tau$ are [conjugate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Conj.lean#L32 "IsConj") in $\operatorname{Sym}(X)$ if and only if they have the same multiset of lengths of the cycles in their [disjoint cycle decompositions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Cycle/Factors.lean#L509 "Equiv.Perm.cycleFactorsFinset_eq_finset"). Fixed points may be counted or not, since both permutations act on the same set; compare the [full cycle type](permutation-cycle-type.md). The class-level form, a bijection from conjugacy classes of $S_n$ to partitions of $n$, is [cycle type classifies conjugacy classes of permutations](../../../NumberTheory/zeta-l-functions/multiple-zeta-values/q-analogues-of-multiple-zeta-values/part-01/exists-conj-classes-perm-equiv-partition.md).

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, Proposition 4.30.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Equiv.Perm.isConj_iff_cycleType_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Cycle/Type.lean#L290 "Equiv.Perm.isConj_iff_cycleType_eq"), in `Mathlib.GroupTheory.Perm.Cycle.Type`.
