# PAIRED DOMINATION is NP-complete

PAIRED DOMINATION is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Haynes and Slater (1998).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PAIRED DOMINATION belongs to NP](paired-domination-mem-np.md), and [SAT reduces to PAIRED DOMINATION](sat-dec-poly-many-one-red-paired-dominat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PAIRED DOMINATION as a decision problem](paired-domination-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PAIRED DOMINATION belongs to NP](paired-domination-mem-np.md)
- [SAT reduces to PAIRED DOMINATION](sat-dec-poly-many-one-red-paired-dominat.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
