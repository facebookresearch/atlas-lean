# PLURALITY CONSTRUCTIVE CONTROL BY DELETING CANDIDATES is NP-complete

PLURALITY CONSTRUCTIVE CONTROL BY DELETING CANDIDATES is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Bartholdi, Tovey and Trick (1992); Faliszewski, Hemaspaandra, Hemaspaandra and Rothe (2009), Table 1.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PLURALITY CONSTRUCTIVE CONTROL BY DELETING CANDIDATES belongs to NP](plurality-constructive-control-deleting-4-2.md), and [SAT reduces to PLURALITY CONSTRUCTIVE CONTROL BY DELETING CANDIDATES](sat-dec-poly-many-one-red-plurality-cons-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PLURALITY CONSTRUCTIVE CONTROL BY DELETING CANDIDATES as a decision problem](plurality-constructive-control-deleting-3.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PLURALITY CONSTRUCTIVE CONTROL BY DELETING CANDIDATES belongs to NP](plurality-constructive-control-deleting-4-2.md)
- [SAT reduces to PLURALITY CONSTRUCTIVE CONTROL BY DELETING CANDIDATES](sat-dec-poly-many-one-red-plurality-cons-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
