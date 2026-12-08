# MAXIMUM ROOTED TRIPLETS CONSISTENCY is NP-complete

The decision problem MAXIMUM ROOTED TRIPLETS CONSISTENCY is NP-complete: it belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Jansson (2001); Bryant (1997); Wu (2004).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM ROOTED TRIPLETS CONSISTENCY belongs to NP](maximum-rooted-triplets-consistency-mem.md), and [SAT reduces to MAXIMUM ROOTED TRIPLETS CONSISTENCY](sat-dec-poly-many-one-red-maximum-rooted.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MAXIMUM ROOTED TRIPLETS CONSISTENCY](maximum-rooted-triplets-consistency-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM ROOTED TRIPLETS CONSISTENCY belongs to NP](maximum-rooted-triplets-consistency-mem.md)
- [SAT reduces to MAXIMUM ROOTED TRIPLETS CONSISTENCY](sat-dec-poly-many-one-red-maximum-rooted.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
