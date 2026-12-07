# CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE is NP-complete

The decision problem CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE belongs to NP](cut-into-connected-components-bounded-si-3-2.md), and [SAT reduces to CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE](sat-dec-poly-many-one-red-cut-into-conne.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE as a decision problem](cut-into-connected-components-bounded-si-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE belongs to NP](cut-into-connected-components-bounded-si-3-2.md)
- [SAT reduces to CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE](sat-dec-poly-many-one-red-cut-into-conne.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 3 (1982), 182-195, doi:10.1016/0196-6774(82)90018-9, problem [6] CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE (reference: A. M. Frieze, "On equitably partitioning a connected graph into connected subgraphs", technical report; transformation from 3DM).
- M. E. Dyer and A. M. Frieze, "On the complexity of partitioning graphs into connected subgraphs", Discrete Applied Mathematics 10 (1985), 139-153, doi:10.1016/0166-218X(85)90008-3, Theorem 2.2.
