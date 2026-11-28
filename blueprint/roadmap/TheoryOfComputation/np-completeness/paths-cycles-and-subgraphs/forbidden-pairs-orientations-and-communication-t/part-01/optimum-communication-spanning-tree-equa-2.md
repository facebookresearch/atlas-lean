# OPTIMUM COMMUNICATION SPANNING TREE is NP-complete with equal requirements

OPTIMUM COMMUNICATION SPANNING TREE is NP-complete with equal requirements: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [ND7], comment; Johnson, Lenstra and Rinnooy Kan (1978).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OPTIMUM COMMUNICATION SPANNING TREE belongs to NP with equal requirements](../part-04/optimum-communication-spanning-tree-equa-2-2.md), and [SAT reduces to OPTIMUM COMMUNICATION SPANNING TREE with equal requirements](../part-04/sat-dec-poly-many-one-red-optimum-commun.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [OPTIMUM COMMUNICATION SPANNING TREE with equal requirements as a decision problem](optimum-communication-spanning-tree-equa.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [OPTIMUM COMMUNICATION SPANNING TREE belongs to NP with equal requirements](../part-04/optimum-communication-spanning-tree-equa-2-2.md)
- [SAT reduces to OPTIMUM COMMUNICATION SPANNING TREE with equal requirements](../part-04/sat-dec-poly-many-one-red-optimum-commun.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
