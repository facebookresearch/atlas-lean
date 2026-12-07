# AC-MATCHING is NP-complete

The AC-MATCHING decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [AC-MATCHING belongs to NP](ac-matching-mem-np.md), and [SAT reduces to AC-MATCHING](sat-dec-poly-many-one-red-ac-matching.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [AC-MATCHING as a decision problem](ac-matching-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [AC-MATCHING belongs to NP](ac-matching-mem-np.md)
- [SAT reduces to AC-MATCHING](sat-dec-poly-many-one-red-ac-matching.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. Benanav, D. Kapur and P. Narendran, "Complexity of matching problems", Journal of Symbolic Computation 3 (1987), 203-216, doi:10.1016/S0747-7171(87)80027-5 (first version in Proc. RTA-85, LNCS 202); the result is recorded in D. Kapur and P. Narendran, "Double-exponential complexity of computing a complete set of AC-unifiers", Proc. 7th IEEE Symposium on Logic in Computer Science (LICS 1992), 11-21, doi:10.1109/LICS.1992.185515, and in M. Ayala-Rincón, M. Fernández, G. Ferreira Silva, T. Kutsia and D. Nantes-Sobrinho, "Certified first-order AC-unification and applications", Journal of Automated Reasoning 68 (2024), article 25, doi:10.1007/s10817-024-09714-5, Section 1 ("the decision problem for AC-matching is NP-complete").
