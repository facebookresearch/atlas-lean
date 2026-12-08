# AC-UNIFICATION is NP-complete

The decision problem AC-UNIFICATION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [AC-UNIFICATION belongs to NP](ac-unification-mem-np.md), and [SAT reduces to AC-UNIFICATION](sat-dec-poly-many-one-red-ac-unification.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Ac Unification Dec](ac-unification-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [AC-UNIFICATION belongs to NP](ac-unification-mem-np.md)
- [SAT reduces to AC-UNIFICATION](sat-dec-poly-many-one-red-ac-unification.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. Kapur and P. Narendran, "Complexity of unification problems with associative-commutative operators", Journal of Automated Reasoning 9 (1992), 261-288, doi:10.1007/BF00245463 (membership in NP, hence NP-completeness); D. Benanav, D. Kapur and P. Narendran, "Complexity of matching problems", Journal of Symbolic Computation 3 (1987), 203-216, doi:10.1016/S0747-7171(87)80027-5 (NP-hardness). Both results, and the definition used here, are recorded in D. Kapur and P. Narendran, "Double-exponential complexity of computing a complete set of AC-unifiers", Proc. 7th IEEE Symposium on Logic in Computer Science (LICS 1992), 11-21, doi:10.1109/LICS.1992.185515, Section 1.
