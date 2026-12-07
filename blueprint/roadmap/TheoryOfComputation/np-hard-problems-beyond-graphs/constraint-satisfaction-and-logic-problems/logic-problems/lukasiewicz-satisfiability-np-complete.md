# ŁUKASIEWICZ LOGIC SATISFIABILITY is NP-complete

The decision problem ŁUKASIEWICZ LOGIC SATISFIABILITY belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ŁUKASIEWICZ LOGIC SATISFIABILITY belongs to NP](lukasiewicz-satisfiability-mem-np.md), and [SAT reduces to ŁUKASIEWICZ LOGIC SATISFIABILITY](sat-dec-poly-many-one-red-lukasiewicz-sa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Lukasiewicz Satisfiability Dec](lukasiewicz-satisfiability-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ŁUKASIEWICZ LOGIC SATISFIABILITY belongs to NP](lukasiewicz-satisfiability-mem-np.md)
- [SAT reduces to ŁUKASIEWICZ LOGIC SATISFIABILITY](sat-dec-poly-many-one-red-lukasiewicz-sa.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. Mundici, "Satisfiability in many-valued sentential logic is NP-complete", Theoretical Computer Science 52 (1987), 145-153, doi:10.1016/0304-3975(87)90083-1.
- Z. Haniková and F. Jankovec, "Satisfiability in Łukasiewicz logic and its unbounded relative", CSL 2026, LIPIcs 363 (2026), 14:1-14:18, doi:10.4230/LIPIcs.CSL.2026.14, Section 2.
