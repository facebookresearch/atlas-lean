# EPT CHORDAL GRAPH RECOGNITION is NP-complete

The decision problem EPT CHORDAL GRAPH RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECOGNITION OF EPT ∩ CHORDAL GRAPHS belongs to NP](ept-chordal-graph-recognition-mem-np.md), and [SAT reduces to RECOGNITION OF EPT ∩ CHORDAL GRAPHS](sat-dec-poly-many-one-red-ept-chordal-gr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EPT CHORDAL GRAPH RECOGNITION as a decision problem](ept-chordal-graph-recognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECOGNITION OF EPT ∩ CHORDAL GRAPHS belongs to NP](ept-chordal-graph-recognition-mem-np.md)
- [SAT reduces to RECOGNITION OF EPT ∩ CHORDAL GRAPHS](sat-dec-poly-many-one-red-ept-chordal-gr.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. C. Golumbic and R. E. Jamison, "Edge and vertex intersection of paths in a tree", Discrete Mathematics 55 (1985), 151-159, doi:10.1016/0012-365X(85)90043-3, Theorem 3 ("It is an NP-complete problem to decide whether a path graph is an EPT graph").
- M. M. Sysło, "Triangulated edge intersection graphs of paths in a tree", Discrete Mathematics 55 (1985), 217-220, doi:10.1016/0012-365X(85)90050-0 (the reference the ISGCI database gives for recognizing EPT ∩ chordal graphs).
