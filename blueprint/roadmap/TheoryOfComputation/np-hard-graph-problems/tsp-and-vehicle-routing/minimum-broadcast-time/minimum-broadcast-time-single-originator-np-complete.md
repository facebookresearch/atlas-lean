# MINIMUM BROADCAST TIME WITH A SINGLE ORIGINATOR is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a simple graph on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, one originator vertex $v_0$ and a positive integer $K$, decide whether information held by $v_0$ can reach every vertex in $K$ rounds, where in each round every informed vertex may pass it along one edge to an uninformed neighbor and no vertex is informed twice in a round.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM BROADCAST TIME belongs to NP with a single originator](minimum-broadcast-time-single-originator-2.md), and [SAT reduces to MINIMUM BROADCAST TIME with a single originator](sat-dec-poly-many-one-red-minimum-broadc-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MINIMUM BROADCAST TIME WITH A SINGLE ORIGINATOR as a decision problem](minimum-broadcast-time-single-originator-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM BROADCAST TIME belongs to NP with a single originator](minimum-broadcast-time-single-originator-2.md)
- [SAT reduces to MINIMUM BROADCAST TIME with a single originator](sat-dec-poly-many-one-red-minimum-broadc-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND49] MINIMUM BROADCAST TIME, p. 219 (comment: "The special case where |V₀| = 1 remains NP-complete").
- P. J. Slater, E. J. Cockayne and S. T. Hedetniemi, "Information dissemination in trees", SIAM Journal on Computing 10 (1981), 692-701, doi:10.1137/0210052.
