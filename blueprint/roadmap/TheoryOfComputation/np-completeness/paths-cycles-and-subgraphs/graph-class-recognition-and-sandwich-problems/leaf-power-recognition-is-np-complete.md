# LEAF POWER RECOGNITION is NP-complete

The decision problem [LEAF POWER RECOGNITION](leaf-power-recognition-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LEAF POWER RECOGNITION belongs to NP](leaf-power-recognition-mem-np.md), and [SAT reduces to LEAF POWER RECOGNITION](sat-dec-poly-many-one-red-leaf-power-rec.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Leaf Power Recognition Dec](leaf-power-recognition-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [LEAF POWER RECOGNITION belongs to NP](leaf-power-recognition-mem-np.md)
- [SAT reduces to LEAF POWER RECOGNITION](sat-dec-poly-many-one-red-leaf-power-rec.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Dupré la Tour, Lafond and Ndiaye (2026), Corollary 1.2; ISGCI, class `gc_649`.
