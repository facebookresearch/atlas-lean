# BIPARTITE CROSSING NUMBER is NP-complete

The BIPARTITE CROSSING NUMBER decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BIPARTITE CROSSING NUMBER belongs to NP](bipartite-crossing-number-mem-np.md), and [SAT reduces to BIPARTITE CROSSING NUMBER](sat-dec-poly-many-one-red-bipartite-cros.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BIPARTITE CROSSING NUMBER as a decision problem](bipartite-crossing-number-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BIPARTITE CROSSING NUMBER belongs to NP](bipartite-crossing-number-mem-np.md)
- [SAT reduces to BIPARTITE CROSSING NUMBER](sat-dec-poly-many-one-red-bipartite-cros.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, "Crossing number is NP-complete", SIAM Journal on Algebraic and Discrete Methods 4(3) (1983), 312-316, doi:10.1137/0604033 (the bipartite crossing number problem for bipartite multigraphs, the intermediate step of the proof, by a transformation from OPTIMAL LINEAR ARRANGEMENT [GT42]).
- C. Buchheim, M. Chimani, C. Gutwenger, M. Jünger and P. Mutzel, "Crossings and planarization", in R. Tamassia (ed.), *Handbook of Graph Drawing and Visualization*, CRC Press (2013), chapter 2, Section 2.3.1, Lemma 2.1 (statement of the problem and a reproduction of the proof).
