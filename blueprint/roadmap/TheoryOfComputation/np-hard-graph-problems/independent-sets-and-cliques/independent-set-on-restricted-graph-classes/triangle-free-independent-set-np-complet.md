# INDEPENDENT SET ON TRIANGLE-FREE GRAPHS is NP-complete

The decision problem INDEPENDENT SET ON TRIANGLE-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDEPENDENT SET belongs to NP on triangle-free graphs](triangle-free-independent-set-mem-np.md), and [INDEPENDENT SET reduces to INDEPENDENT SET on triangle-free graphs](ind-set-dec-poly-many-one-red-triangle-f.md), a reduction in the direction from INDEPENDENT SET to this problem. Since INDEPENDENT SET is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INDEPENDENT SET ON TRIANGLE-FREE GRAPHS as a decision problem](triangle-free-independent-set-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDEPENDENT SET belongs to NP on triangle-free graphs](triangle-free-independent-set-mem-np.md)
- [INDEPENDENT SET reduces to INDEPENDENT SET on triangle-free graphs](ind-set-dec-poly-many-one-red-triangle-f.md)
- [INDEPENDENT-SET is NP-complete](../clique-independent-set-and-vertex-cover/part-08/ind-set-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT20] INDEPENDENT SET.
- S. Poljak, "A note on stable sets and colorings of graphs", Commentationes Mathematicae Universitatis Carolinae 15 (1974), 307-309.
