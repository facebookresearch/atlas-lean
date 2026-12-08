# MAXIMUM k-CUT is NP-complete

The decision problem MAXIMUM k-CUT lies in NP, and every
decision problem in NP has a polynomial-time many-one reduction to MAXIMUM k-CUT.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM k-CUT belongs to NP](max-kcut-mem-np.md), and [SAT reduces to MAXIMUM k-CUT](sat-dec-poly-many-one-red-max-kcut.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM k-CUT as a decision problem](max-kcut-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM k-CUT belongs to NP](max-kcut-mem-np.md)
- [SAT reduces to MAXIMUM k-CUT](sat-dec-poly-many-one-red-max-kcut.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), MAXIMUM k-CUT (the case $k = 2$ is MAX CUT).
