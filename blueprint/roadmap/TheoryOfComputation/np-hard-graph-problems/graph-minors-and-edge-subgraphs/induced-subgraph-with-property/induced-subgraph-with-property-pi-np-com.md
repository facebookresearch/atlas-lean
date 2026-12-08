# INDUCED SUBGRAPH WITH PROPERTY Π is NP-complete

Let $\Pi$ be a graph property that is [hereditary](is-hereditary.md) and
[nontrivial](is-nontrivial.md), and whose [recognition problem](property-dec.md) is in P. Then
the decision problem [INDUCED SUBGRAPH WITH PROPERTY
Π](induced-subgraph-with-property-pi-dec.md) for $\Pi$ belongs to NP, and every decision problem
in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDUCED SUBGRAPH WITH PROPERTY Π belongs to NP for every hereditary, nontrivial property `Π` that can be tested in polynomial time](induced-subgraph-with-property-pi-mem-np.md), and [SAT reduces to INDUCED SUBGRAPH WITH PROPERTY Π for every hereditary, nontrivial property `Π` that can be tested in polynomial time](sat-dec-poly-many-one-red-induced-subgra.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INDUCED SUBGRAPH WITH PROPERTY Π as a decision problem](induced-subgraph-with-property-pi-dec.md)
- [Is Hereditary](is-hereditary.md)
- [Is Nontrivial](is-nontrivial.md)
- [Recognizing a graph property](property-dec.md)
- [The complexity class P](../../../structural-complexity/time-and-space-classes/the-classes-p-np-and-conp/p.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDUCED SUBGRAPH WITH PROPERTY Π belongs to NP for every hereditary, nontrivial property `Π` that can be tested in polynomial time](induced-subgraph-with-property-pi-mem-np.md)
- [SAT reduces to INDUCED SUBGRAPH WITH PROPERTY Π for every hereditary, nontrivial property `Π` that can be tested in polynomial time](sat-dec-poly-many-one-red-induced-subgra.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT21] INDUCED SUBGRAPH WITH PROPERTY Π.
- J. M. Lewis and M. Yannakakis, "The node-deletion problem for hereditary properties is NP-complete", Journal of Computer and System Sciences 20 (1980), 219-230, doi:10.1016/0022-0000(80)90060-4.
- V. Raman and S. Sikdar, "Parameterized complexity of the induced subgraph problem in directed graphs", Information Processing Letters 104 (2007), 79-85, doi:10.1016/j.ipl.2007.05.005 (Section 2 restates the Lewis-Yannakakis theorem: NP-hard for every nontrivial hereditary property, NP-complete when the property can moreover be tested in polynomial time).
