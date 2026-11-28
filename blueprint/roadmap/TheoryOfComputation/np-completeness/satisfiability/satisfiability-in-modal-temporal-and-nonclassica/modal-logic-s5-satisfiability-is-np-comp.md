# MODAL LOGIC S5-SATISFIABILITY is NP-complete

The decision problem [MODAL LOGIC S5-SATISFIABILITY](modal-logic-s5-satisfiability-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MODAL LOGIC S5-SATISFIABILITY belongs to NP](modal-logic-s5-satisfiability-mem-np.md), and [SAT reduces to MODAL LOGIC S5-SATISFIABILITY](sat-dec-poly-many-one-red-modal-logic-s5.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Modal Logic S5 Satisfiability Dec](modal-logic-s5-satisfiability-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MODAL LOGIC S5-SATISFIABILITY belongs to NP](modal-logic-s5-satisfiability-mem-np.md)
- [SAT reduces to MODAL LOGIC S5-SATISFIABILITY](sat-dec-poly-many-one-red-modal-logic-s5.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [LO13]; Ladner (1977).
