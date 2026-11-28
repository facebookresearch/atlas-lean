# UPWARD PLANARITY TESTING is NP-complete

The following holds: the decision problem UPWARD PLANARITY TESTING belongs to the class NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Feasibility asks for a planar straight-line upward drawing; by Di Battista and Tamassia, a digraph is upward planar exactly when it has such a drawing.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UPWARD PLANARITY TESTING belongs to NP](upward-planarity-testing-mem-np.md), and [SAT reduces to UPWARD PLANARITY TESTING](sat-dec-poly-many-one-red-upward-planari.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UPWARD PLANARITY TESTING as a decision problem](upward-planarity-testing-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UPWARD PLANARITY TESTING belongs to NP](upward-planarity-testing-mem-np.md)
- [SAT reduces to UPWARD PLANARITY TESTING](sat-dec-poly-many-one-red-upward-planari.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Garg and R. Tamassia, "On the computational complexity of upward and rectilinear planarity testing", *SIAM Journal on Computing* 31 (2001), 601-625, doi:10.1137/S0097539794277123.
- G. Di Battista and R. Tamassia, "Algorithms for plane representations of acyclic digraphs", *Theoretical Computer Science* 61 (1988), 175-198, doi:10.1016/0304-3975(88)90123-5.
