# POWER DOMINATING SET is NP-complete

POWER DOMINATING SET is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Haynes, Hedetniemi, Hedetniemi, and Henning (2002).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [POWER DOMINATING SET belongs to NP](power-dominating-set-mem-np.md), and [SAT reduces to POWER DOMINATING SET](sat-dec-poly-many-one-red-power-dominati.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [POWER DOMINATING SET as a decision problem](power-dominating-set-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [POWER DOMINATING SET belongs to NP](power-dominating-set-mem-np.md)
- [SAT reduces to POWER DOMINATING SET](sat-dec-poly-many-one-red-power-dominati.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
