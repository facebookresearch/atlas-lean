# RECTILINEAR PLANARITY TESTING is NP-complete

RECTILINEAR PLANARITY TESTING is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garg and Tamassia (2001).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECTILINEAR PLANARITY TESTING belongs to NP](rectilinear-planarity-mem-np.md), and [SAT reduces to RECTILINEAR PLANARITY TESTING](sat-dec-poly-many-one-red-rectilinear-pl.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [RECTILINEAR PLANARITY TESTING as a decision problem](rectilinear-planarity-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECTILINEAR PLANARITY TESTING belongs to NP](rectilinear-planarity-mem-np.md)
- [SAT reduces to RECTILINEAR PLANARITY TESTING](sat-dec-poly-many-one-red-rectilinear-pl.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
