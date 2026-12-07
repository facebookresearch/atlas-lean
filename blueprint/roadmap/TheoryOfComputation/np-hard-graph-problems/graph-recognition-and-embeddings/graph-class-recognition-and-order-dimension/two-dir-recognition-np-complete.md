# RECOGNITION OF 2-DIR GRAPHS is NP-complete

The decision problem RECOGNITION OF 2-DIR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECOGNITION OF 2-DIR GRAPHS belongs to NP](part-02/two-dir-recognition-mem-np.md), and [SAT reduces to RECOGNITION OF 2-DIR GRAPHS](part-02/sat-dec-poly-many-one-red-two-dir-recogn.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Two Dir Recognition Dec](two-dir-recognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECOGNITION OF 2-DIR GRAPHS belongs to NP](part-02/two-dir-recognition-mem-np.md)
- [SAT reduces to RECOGNITION OF 2-DIR GRAPHS](part-02/sat-dec-poly-many-one-red-two-dir-recogn.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Kratochvíl and J. Matoušek, "NP-hardness results for intersection graphs", Commentationes Mathematicae Universitatis Carolinae 30 (1989), 761-773, http://dml.cz/dmlcz/106799 (Theorem 1: "RECOG(k-DIR) and RECOG(PURE-k-DIR), for every k ≥ 2, are NP-complete"; Proposition 5, whose proof for 2-DIR is deferred to the next reference).
- J. Kratochvíl, "A special planar satisfiability problem and a consequence of its NP-completeness", Discrete Applied Mathematics 52 (1994), 233-252, doi:10.1016/0166-218X(94)90143-0.
- ISGCI, *Information System on Graph Classes and their Inclusions*, class "2-DIR" (gc_864), problem Recognition: NP-complete.
