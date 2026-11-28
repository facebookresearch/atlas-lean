# REMEMBERED LENGTH is NP-complete

REMEMBERED LENGTH is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Eua-anant, Apinyanon, Jirachaisri, Ruangsuksriwong and Ruangwises (2025).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [REMEMBERED LENGTH belongs to NP](remembered-length-mem-np.md), and [SAT reduces to REMEMBERED LENGTH](sat-dec-poly-many-one-red-remembered-len.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [REMEMBERED LENGTH as a decision problem](remembered-length-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [REMEMBERED LENGTH belongs to NP](remembered-length-mem-np.md)
- [SAT reduces to REMEMBERED LENGTH](sat-dec-poly-many-one-red-remembered-len.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
