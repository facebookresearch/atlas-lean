# DOMINATING SET ON LOCALLY CONNECTED GRAPHS is NP-complete

The decision problem DOMINATING SET ON LOCALLY CONNECTED GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINATING SET on locally connected graphs belongs to NP](dominating-set-locally-connected-mem-np.md), and [SAT reduces to DOMINATING SET on locally connected graphs](sat-dec-poly-many-one-red-dominating-set-12.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINATING SET ON LOCALLY CONNECTED GRAPHS as a decision problem](dominating-set-locally-connected-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINATING SET on locally connected graphs belongs to NP](dominating-set-locally-connected-mem-np.md)
- [SAT reduces to DOMINATING SET on locally connected graphs](sat-dec-poly-many-one-red-dominating-set-12.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET.
- ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_932` (locally connected, https://www.graphclasses.org/classes/gc_932.html), problem Domination: NP-complete, with its note 1506 (communicated by A. Leitert): adding a true twin to every vertex gives a locally connected graph with the same domination number.
