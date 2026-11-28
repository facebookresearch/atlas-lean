# PIPE MANIA is NP-complete

PIPE MANIA is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Viglietta (2014), Section 3.7.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PIPE MANIA belongs to NP](pipe-mania-mem-np.md), and [SAT reduces to PIPE MANIA](sat-dec-poly-many-one-red-pipe-mania.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PIPE MANIA as a decision problem](pipe-mania-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PIPE MANIA belongs to NP](pipe-mania-mem-np.md)
- [SAT reduces to PIPE MANIA](sat-dec-poly-many-one-red-pipe-mania.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
