# DEFECTIVE CONCENTRATOR is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given an acyclic directed graph on $\{0, \dots, n - 1\}$, given by a list of distinct loopless arcs, and disjoint lists $I$ and $O$ of distinct input and output vertices with $|O| \le |I|$, decide whether the graph fails to be a concentrator, that is, whether some set of $|O|$ inputs cannot be joined to the outputs by that many pairwise vertex-disjoint directed paths.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DEFECTIVE CONCENTRATOR belongs to NP](defective-concentrator-mem-np.md), and [SAT reduces to DEFECTIVE CONCENTRATOR](sat-dec-poly-many-one-red-defective-conc.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DEFECTIVE CONCENTRATOR as a decision problem](defective-concentrator-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DEFECTIVE CONCENTRATOR belongs to NP](defective-concentrator-mem-np.md)
- [SAT reduces to DEFECTIVE CONCENTRATOR](sat-dec-poly-many-one-red-defective-conc.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6(1) (1985), 145-159, doi:10.1016/0196-6774(85)90025-2, problem [8] DEFECTIVE SUPERCONCENTRATOR, comment ("Also NP-complete are the problems of identifying defective ... 'concentrators'").
- M. Blum, R. M. Karp, O. Vornberger, C. H. Papadimitriou and M. Yannakakis, "The complexity of testing whether a graph is a superconcentrator", Information Processing Letters 13(4-5) (1981), 164-167, doi:10.1016/0020-0190(81)90050-8.
