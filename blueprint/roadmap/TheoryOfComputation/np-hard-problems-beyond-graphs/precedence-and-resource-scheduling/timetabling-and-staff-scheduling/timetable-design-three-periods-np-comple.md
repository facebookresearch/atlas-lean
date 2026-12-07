# TIMETABLE DESIGN WITH THREE PERIODS is NP-complete

The decision problem TIMETABLE DESIGN WITH THREE PERIODS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TIMETABLE DESIGN belongs to NP with `|H| = 3`, `A(t) = H` for every task, and `R(c, t) ∈ {0, 1}`](timetable-design-three-periods-mem-np.md), and [SAT reduces to TIMETABLE DESIGN with `|H| = 3`, `A(t) = H` for every task, and `R(c, t) ∈ {0, 1}`](sat-dec-poly-many-one-red-timetable-desi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TIMETABLE DESIGN WITH THREE PERIODS as a decision problem](timetable-design-three-periods-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TIMETABLE DESIGN belongs to NP with `|H| = 3`, `A(t) = H` for every task, and `R(c, t) ∈ {0, 1}`](timetable-design-three-periods-mem-np.md)
- [SAT reduces to TIMETABLE DESIGN with `|H| = 3`, `A(t) = H` for every task, and `R(c, t) ∈ {0, 1}`](sat-dec-poly-many-one-red-timetable-desi.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 243, problem [SS19] TIMETABLE DESIGN, comment: "Remains NP-complete even if `|H| = 3`, `A(t) = H` for all `t ∈ T`, and each `R(c, t) ∈ {0, 1}`".
- S. Even, A. Itai, and A. Shamir, "On the complexity of timetable and multicommodity flow problems", SIAM Journal on Computing 5 (1976), 691-703, doi:10.1137/0205048 (the reference Garey and Johnson give for [SS19]).
