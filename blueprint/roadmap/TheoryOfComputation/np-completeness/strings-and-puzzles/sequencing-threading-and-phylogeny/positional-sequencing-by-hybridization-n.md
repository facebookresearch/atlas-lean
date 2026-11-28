# POSITIONAL SEQUENCING BY HYBRIDIZATION is NP-complete

POSITIONAL SEQUENCING BY HYBRIDIZATION is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Ben-Dor, Pe'er, Shamir and Sharan (2001).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [POSITIONAL SEQUENCING BY HYBRIDIZATION belongs to NP](positional-sequencing-by-hybridization-m.md), and [SAT reduces to POSITIONAL SEQUENCING BY HYBRIDIZATION](sat-dec-poly-many-one-red-positional-seq.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [POSITIONAL SEQUENCING BY HYBRIDIZATION as a decision problem](positional-sequencing-by-hybridization-d.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [POSITIONAL SEQUENCING BY HYBRIDIZATION belongs to NP](positional-sequencing-by-hybridization-m.md)
- [SAT reduces to POSITIONAL SEQUENCING BY HYBRIDIZATION](sat-dec-poly-many-one-red-positional-seq.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
