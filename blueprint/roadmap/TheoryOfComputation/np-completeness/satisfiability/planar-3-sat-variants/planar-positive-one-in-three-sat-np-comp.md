# PLANAR POSITIVE ONE-IN-THREE 3SAT is NP-complete

PLANAR POSITIVE ONE-IN-THREE 3SAT is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Moore and Robson (2001), Section 3.1 (Laroche, 1992).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PLANAR POSITIVE ONE-IN-THREE 3SAT belongs to NP](planar-positive-one-in-three-sat-mem-np.md), and [SAT reduces to PLANAR POSITIVE ONE-IN-THREE 3SAT](sat-dec-poly-many-one-red-planar-positiv.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PLANAR POSITIVE ONE-IN-THREE 3SAT as a decision problem](planar-positive-one-in-three-sat-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PLANAR POSITIVE ONE-IN-THREE 3SAT belongs to NP](planar-positive-one-in-three-sat-mem-np.md)
- [SAT reduces to PLANAR POSITIVE ONE-IN-THREE 3SAT](sat-dec-poly-many-one-red-planar-positiv.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)
