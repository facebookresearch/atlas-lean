# UPGRADING SPANNING TREE is NP-complete

The following holds: the decision problem UPGRADING SPANNING TREE belongs to the class NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UPGRADING SPANNING TREE belongs to NP](upgrading-spanning-tree-mem-np.md), and [SAT reduces to UPGRADING SPANNING TREE](sat-dec-poly-many-one-red-upgrading-span.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UPGRADING SPANNING TREE as a decision problem](upgrading-spanning-tree-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UPGRADING SPANNING TREE belongs to NP](upgrading-spanning-tree-mem-np.md)
- [SAT reduces to UPGRADING SPANNING TREE](sat-dec-poly-many-one-red-upgrading-span.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. O. Krumke, M. V. Marathe, H. Noltemeier, R. Ravi, S. S. Ravi, R. Sundaram and H.-C. Wirth, "Improving minimum cost spanning trees by upgrading nodes", *Journal of Algorithms* 33 (1999), 92-111, Definition 2 and the proof of Lemma 16, pp. 109-110 (a reduction from MINIMUM DOMINATING SET), doi:10.1006/jagm.1999.1021.
- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, MINIMUM UPGRADING SPANNING TREE.
