# CLOSEST STRING is NP-complete

The CLOSEST STRING decision problem belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLOSEST STRING belongs to NP](closest-string-mem-np.md), and [SAT reduces to CLOSEST STRING](sat-dec-poly-many-one-red-closest-string.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The CLOSEST STRING decision problem](closest-string-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLOSEST STRING belongs to NP](closest-string-mem-np.md)
- [SAT reduces to CLOSEST STRING](sat-dec-poly-many-one-red-closest-string.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Kevin Lanctot, Ming Li, Bin Ma, Shaojiu Wang and Louxin Zhang, "Distinguishing string selection problems", Information and Computation 185 (2003), 41-55; Moti Frances and Ami Litman, "On covering problems of codes" (1997).
