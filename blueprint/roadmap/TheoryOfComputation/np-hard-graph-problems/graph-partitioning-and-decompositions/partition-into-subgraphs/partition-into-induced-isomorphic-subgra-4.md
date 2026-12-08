# PARTITION INTO INDUCED ISOMORPHIC SUBGRAPHS is NP-complete

The decision problem PARTITION INTO INDUCED ISOMORPHIC SUBGRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO ISOMORPHIC SUBGRAPHS, in Garey and Johnson's induced form, belongs to NP](partition-into-induced-isomorphic-subgra-4-2.md), and [SAT reduces to PARTITION INTO ISOMORPHIC SUBGRAPHS, in Garey and Johnson's induced form,](sat-dec-poly-many-one-red-partition-into-6.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO INDUCED ISOMORPHIC SUBGRAPHS as a decision problem](partition-into-induced-isomorphic-subgra-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO ISOMORPHIC SUBGRAPHS, in Garey and Johnson's induced form, belongs to NP](partition-into-induced-isomorphic-subgra-4-2.md)
- [SAT reduces to PARTITION INTO ISOMORPHIC SUBGRAPHS, in Garey and Johnson's induced form,](sat-dec-poly-many-one-red-partition-into-6.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 193, problem [GT12] PARTITION INTO ISOMORPHIC SUBGRAPHS (main entry), credited there to [Kirkpatrick and Hell, 1978], transformation from 3DM.
- D. G. Kirkpatrick and P. Hell, "On the completeness of a generalized matching problem", Proceedings of the 10th Annual ACM Symposium on Theory of Computing (1978), 240-245, doi:10.1145/800133.804353.
