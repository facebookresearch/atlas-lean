# PLANAR 3-INDEX ASSIGNMENT is NP-complete

PLANAR 3-INDEX ASSIGNMENT is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Frieze (1983); Ćustić, Klinz and Woeginger (2014).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PLANAR 3-INDEX ASSIGNMENT belongs to NP](planar-three-index-assignment-mem-np.md), and [SAT reduces to PLANAR 3-INDEX ASSIGNMENT](sat-dec-poly-many-one-red-planar-three-i.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PLANAR 3-INDEX ASSIGNMENT as a decision problem](planar-three-index-assignment-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PLANAR 3-INDEX ASSIGNMENT belongs to NP](planar-three-index-assignment-mem-np.md)
- [SAT reduces to PLANAR 3-INDEX ASSIGNMENT](sat-dec-poly-many-one-red-planar-three-i.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
