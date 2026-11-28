# PROPORTIONAL APPROVAL VOTING WINNER DETERMINATION is NP-complete

PROPORTIONAL APPROVAL VOTING WINNER DETERMINATION is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Aziz, Gaspers, Gudmundsson, Mackenzie, Mattei and Walsh (2015), Theorem 2 and Corollary 1.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PROPORTIONAL APPROVAL VOTING WINNER DETERMINATION belongs to NP](proportional-approval-voting-winner-mem.md), and [INDEPENDENT SET reduces to PROPORTIONAL APPROVAL VOTING WINNER DETERMINATION](ind-set-dec-poly-many-one-red-proportion.md), a reduction in the direction from INDEPENDENT SET to this problem. Since INDEPENDENT SET is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PROPORTIONAL APPROVAL VOTING WINNER DETERMINATION as a decision problem](proportional-approval-voting-winner-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PROPORTIONAL APPROVAL VOTING WINNER DETERMINATION belongs to NP](proportional-approval-voting-winner-mem.md)
- [INDEPENDENT SET reduces to PROPORTIONAL APPROVAL VOTING WINNER DETERMINATION](ind-set-dec-poly-many-one-red-proportion.md)
- [INDEPENDENT-SET is NP-complete](../../graph-covering-and-domination/clique-independent-set-and-vertex-cover/part-08/ind-set-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
