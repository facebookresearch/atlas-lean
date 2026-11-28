# ŁUKASIEWICZ LOGIC SATISFIABILITY is NP-complete

The decision problem [ŁUKASIEWICZ LOGIC SATISFIABILITY](lukasiewicz-satisfiability-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ŁUKASIEWICZ LOGIC SATISFIABILITY belongs to NP](lukasiewicz-satisfiability-mem-np.md), and [SAT reduces to ŁUKASIEWICZ LOGIC SATISFIABILITY](sat-dec-poly-many-one-red-lukasiewicz-sa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Lukasiewicz Satisfiability Dec](lukasiewicz-satisfiability-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ŁUKASIEWICZ LOGIC SATISFIABILITY belongs to NP](lukasiewicz-satisfiability-mem-np.md)
- [SAT reduces to ŁUKASIEWICZ LOGIC SATISFIABILITY](sat-dec-poly-many-one-red-lukasiewicz-sa.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Mundici (1987); language and semantics as in Haniková and Jankovec (2026), Section 2.
