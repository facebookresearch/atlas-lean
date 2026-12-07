# EVEN HOLE THROUGH A GIVEN VERTEX is NP-complete

The decision problem EVEN HOLE THROUGH A GIVEN VERTEX belongs to NP, and every decision problem
in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EVEN HOLE THROUGH A GIVEN VERTEX belongs to NP](even-hole-through-vertex-mem-np.md), and [SAT reduces to EVEN HOLE THROUGH A GIVEN VERTEX](sat-dec-poly-many-one-red-even-hole-thro.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EVEN HOLE THROUGH A GIVEN VERTEX as a decision problem](even-hole-through-vertex-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EVEN HOLE THROUGH A GIVEN VERTEX belongs to NP](even-hole-through-vertex-mem-np.md)
- [SAT reduces to EVEN HOLE THROUGH A GIVEN VERTEX](sat-dec-poly-many-one-red-even-hole-thro.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. Bienstock, "On the complexity of testing for odd holes and induced odd paths", Discrete Mathematics 90 (1991), 85-92, doi:10.1016/0012-365X(91)90098-M, and "Corrigendum", Discrete Mathematics 102 (1992), 109, doi:10.1016/0012-365X(92)90357-L.
- H.-T. Cheong and H.-I. Lu, "Finding a shortest even hole in polynomial time", Journal of Graph Theory 99 (2022), 425-434, doi:10.1002/jgt.22748 (arXiv:2008.06740; abstract: "Bienstock [DM 1991 and 1992] proved that detecting an even (respectively, odd) hole containing a given vertex is NP-complete").
