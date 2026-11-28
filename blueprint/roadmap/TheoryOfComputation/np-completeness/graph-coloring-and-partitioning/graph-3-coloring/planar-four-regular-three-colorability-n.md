# PLANAR 4-REGULAR GRAPH 3-COLORABILITY is NP-complete

PLANAR 4-REGULAR GRAPH 3-COLORABILITY is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Dailey (1980).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PLANAR 4-REGULAR GRAPH 3-COLORABILITY belongs to NP](planar-four-regular-three-colorability-m.md), and [SAT reduces to PLANAR 4-REGULAR GRAPH 3-COLORABILITY](sat-dec-poly-many-one-red-planar-four-re.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PLANAR 4-REGULAR GRAPH 3-COLORABILITY as a decision problem](planar-four-regular-three-colorability-d.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PLANAR 4-REGULAR GRAPH 3-COLORABILITY belongs to NP](planar-four-regular-three-colorability-m.md)
- [SAT reduces to PLANAR 4-REGULAR GRAPH 3-COLORABILITY](sat-dec-poly-many-one-red-planar-four-re.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
