# PLURALITY DESTRUCTIVE CONTROL BY ADDING CANDIDATES is NP-complete

PLURALITY DESTRUCTIVE CONTROL BY ADDING CANDIDATES is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Hemaspaandra, Hemaspaandra and Rothe (2007); Faliszewski, Hemaspaandra, Hemaspaandra and Rothe (2009), Table 1.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PLURALITY DESTRUCTIVE CONTROL BY ADDING CANDIDATES belongs to NP](plurality-destructive-control-adding-can-3-2.md), and [SAT reduces to PLURALITY DESTRUCTIVE CONTROL BY ADDING CANDIDATES](sat-dec-poly-many-one-red-plurality-dest.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PLURALITY DESTRUCTIVE CONTROL BY ADDING CANDIDATES as a decision problem](plurality-destructive-control-adding-can-2.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PLURALITY DESTRUCTIVE CONTROL BY ADDING CANDIDATES belongs to NP](plurality-destructive-control-adding-can-3-2.md)
- [SAT reduces to PLURALITY DESTRUCTIVE CONTROL BY ADDING CANDIDATES](sat-dec-poly-many-one-red-plurality-dest.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
