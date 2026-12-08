# LONGEST COMMON SUBSEQUENCE is NP-complete

The LONGEST COMMON SUBSEQUENCE decision
problem, over binary strings, belongs to NP, and every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LONGEST COMMON SUBSEQUENCE of a list of binary strings belongs to NP](longest-common-subsequence-mem-np.md), and [SAT reduces to LONGEST COMMON SUBSEQUENCE of a list of binary strings](sat-dec-poly-many-one-red-longest-common.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The LONGEST COMMON SUBSEQUENCE decision problem](longest-common-subsequence-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [LONGEST COMMON SUBSEQUENCE of a list of binary strings belongs to NP](longest-common-subsequence-mem-np.md)
- [SAT reduces to LONGEST COMMON SUBSEQUENCE of a list of binary strings](sat-dec-poly-many-one-red-longest-common.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), LONGEST COMMON SUBSEQUENCE; David Maier, "The complexity of some problems on subsequences and supersequences" (1978).
