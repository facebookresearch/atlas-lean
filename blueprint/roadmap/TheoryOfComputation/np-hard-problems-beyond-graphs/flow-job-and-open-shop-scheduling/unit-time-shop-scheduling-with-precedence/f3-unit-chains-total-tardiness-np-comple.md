# THREE-MACHINE UNIT-TIME FLOW SHOP WITH CHAINS, TOTAL TARDINESS is NP-complete

The decision problem THREE-MACHINE UNIT-TIME FLOW SHOP WITH CHAINS, TOTAL TARDINESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FLOW SHOP `F3|p_ij=1;chains|ΣT_i` belongs to NP](f3-unit-chains-total-tardiness-mem-np.md), and [SAT reduces to FLOW SHOP `F3|p_ij=1;chains|ΣT_i`](sat-dec-poly-many-one-red-f3-unit-chains.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-MACHINE UNIT-TIME FLOW SHOP WITH CHAINS, TOTAL TARDINESS as a decision problem](f3-unit-chains-total-tardiness-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FLOW SHOP `F3|p_ij=1;chains|ΣT_i` belongs to NP](f3-unit-chains-total-tardiness-mem-np.md)
- [SAT reduces to FLOW SHOP `F3|p_ij=1;chains|ΣT_i`](sat-dec-poly-many-one-red-f3-unit-chains.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker and S. Knust, "Complexity results for single-machine problems with positive finish-start time-lags", Computing 63 (1999), 299-316, doi:10.1007/s006070050036; recorded as strongly NP-hard (a minimal NP-hard problem) in P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Flow-shop problems without preemption" (University of Osnabrück, http://www2.informatik.uni-osnabrueck.de/knust/class/), problem `F3|p_ij=1;chains|ΣT_i`, credited to Brucker and Knust (1999).
