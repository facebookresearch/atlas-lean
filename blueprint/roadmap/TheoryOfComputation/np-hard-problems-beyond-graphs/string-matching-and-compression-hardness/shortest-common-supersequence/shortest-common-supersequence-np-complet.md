# SHORTEST COMMON SUPERSEQUENCE is NP-complete

The SHORTEST COMMON SUPERSEQUENCE decision
problem over binary strings belongs to NP, and every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SHORTEST COMMON SUPERSEQUENCE belongs to NP](shortest-common-supersequence-mem-np.md), and [SAT reduces to SHORTEST COMMON SUPERSEQUENCE](sat-dec-poly-many-one-red-shortest-commo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The SHORTEST COMMON SUPERSEQUENCE decision problem](shortest-common-supersequence-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SHORTEST COMMON SUPERSEQUENCE belongs to NP](shortest-common-supersequence-mem-np.md)
- [SAT reduces to SHORTEST COMMON SUPERSEQUENCE](sat-dec-poly-many-one-red-shortest-commo.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Kari-Jouko Räihä and Esko Ukkonen, "The shortest common supersequence problem over binary alphabet is NP-complete", Theoretical Computer Science 16 (1981), 187-198. (David Maier, "The complexity of some problems on subsequences and supersequences", JACM 25 (1978), 322-336, proves SCS only for a five-symbol alphabet; the binary case is Räihä-Ukkonen.)
