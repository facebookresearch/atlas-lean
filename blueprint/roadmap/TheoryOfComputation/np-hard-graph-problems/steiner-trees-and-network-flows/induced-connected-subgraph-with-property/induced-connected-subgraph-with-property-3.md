# INDUCED CONNECTED SUBGRAPH WITH PROPERTY Π is NP-complete

Let $\Pi$ be a graph property that is
[hereditary](../../graph-minors-and-edge-subgraphs/induced-subgraph-with-property/is-hereditary.md) and [nontrivial on connected
graphs](is-connected-nontrivial.md), and whose [recognition
problem](../../graph-minors-and-edge-subgraphs/induced-subgraph-with-property/property-dec.md) is in P. Then the decision problem
[INDUCED CONNECTED SUBGRAPH WITH PROPERTY Π](induced-connected-subgraph-with-property-2.md) for
$\Pi$ belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction
to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDUCED CONNECTED SUBGRAPH WITH PROPERTY Π belongs to NP for every hereditary property `Π` that holds for arbitrarily large connected graphs but not for all connected graphs and can be tested in polynomial time](induced-connected-subgraph-with-property-3-2.md), and [SAT reduces to INDUCED CONNECTED SUBGRAPH WITH PROPERTY Π for every hereditary property `Π` that holds for arbitrarily large connected graphs but not for all connected graphs and can be tested in polynomial time](sat-dec-poly-many-one-red-induced-connec.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INDUCED CONNECTED SUBGRAPH WITH PROPERTY Π as a decision problem](induced-connected-subgraph-with-property-2.md)
- [Is Hereditary](../../graph-minors-and-edge-subgraphs/induced-subgraph-with-property/is-hereditary.md)
- [Is Connected Nontrivial](is-connected-nontrivial.md)
- [Recognizing a graph property](../../graph-minors-and-edge-subgraphs/induced-subgraph-with-property/property-dec.md)
- [The complexity class P](../../../structural-complexity/time-and-space-classes/the-classes-p-np-and-conp/p.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDUCED CONNECTED SUBGRAPH WITH PROPERTY Π belongs to NP for every hereditary property `Π` that holds for arbitrarily large connected graphs but not for all connected graphs and can be tested in polynomial time](induced-connected-subgraph-with-property-3-2.md)
- [SAT reduces to INDUCED CONNECTED SUBGRAPH WITH PROPERTY Π for every hereditary property `Π` that holds for arbitrarily large connected graphs but not for all connected graphs and can be tested in polynomial time](sat-dec-poly-many-one-red-induced-connec.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT22] INDUCED CONNECTED SUBGRAPH WITH PROPERTY Π.
- M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proc. 10th ACM Symposium on Theory of Computing (STOC 1978), 253-264, doi:10.1145/800133.804355.
- M. Yannakakis, "The effect of a connectivity requirement on the complexity of maximum subgraph problems", Journal of the ACM 26 (1979), 618-630, doi:10.1145/322154.322157.
