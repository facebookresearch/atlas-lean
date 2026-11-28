# ROOTED TREE ARRANGEMENT is NP-complete

ROOTED TREE ARRANGEMENT is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [GT45]; Gavril (1977).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ROOTED TREE ARRANGEMENT belongs to NP](rooted-tree-arrangement-mem-np.md), and [SAT reduces to ROOTED TREE ARRANGEMENT](sat-dec-poly-many-one-red-rooted-tree-ar.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ROOTED TREE ARRANGEMENT as a decision problem](rooted-tree-arrangement-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ROOTED TREE ARRANGEMENT belongs to NP](rooted-tree-arrangement-mem-np.md)
- [SAT reduces to ROOTED TREE ARRANGEMENT](sat-dec-poly-many-one-red-rooted-tree-ar.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
