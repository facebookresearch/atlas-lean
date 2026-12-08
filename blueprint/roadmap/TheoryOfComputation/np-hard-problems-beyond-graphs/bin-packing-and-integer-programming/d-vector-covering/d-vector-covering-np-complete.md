# D-VECTOR COVERING (list of vectors) is NP-complete

The D-VECTOR COVERING decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [D-VECTOR COVERING (list of vectors) belongs to NP](d-vector-covering-mem-np.md), and [SAT reduces to D-VECTOR COVERING (list of vectors)](sat-dec-poly-many-one-red-d-vector-cover.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [D-VECTOR COVERING as a decision problem](d-vector-covering-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [D-VECTOR COVERING (list of vectors) belongs to NP](d-vector-covering-mem-np.md)
- [SAT reduces to D-VECTOR COVERING (list of vectors)](sat-dec-poly-many-one-red-d-vector-cover.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, web edition (2000), problem MAXIMUM D-VECTOR COVERING (decision version).
- S. F. Assmann, D. S. Johnson, D. J. Kleitman and J. Y.-T. Leung, "On a dual version of the one-dimensional bin packing problem", Journal of Algorithms 5(4) (1984), 502-525, doi:10.1016/0196-6774(84)90004-x (bin covering, the case $d = 1$; the paper was not available, and its NP-hardness result is the one recorded by J. Csirik, J. B. G. Frenk, M. Labbé and S. Zhang, "Two simple algorithms for bin covering", Acta Cybernetica 14(1) (1999), 13-25).
