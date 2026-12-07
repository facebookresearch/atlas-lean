# GATE MATRIX LAYOUT is NP-complete

The decision problem [GATE MATRIX LAYOUT](gate-matrix-layout-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GATE MATRIX LAYOUT belongs to NP](gate-matrix-layout-mem-np.md), and [SAT reduces to GATE MATRIX LAYOUT](sat-dec-poly-many-one-red-gate-matrix-la.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Gate Matrix Layout Dec](gate-matrix-layout-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GATE MATRIX LAYOUT belongs to NP](gate-matrix-layout-mem-np.md)
- [SAT reduces to GATE MATRIX LAYOUT](sat-dec-poly-many-one-red-gate-matrix-la.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. Kashiwabara and T. Fujisawa, "An NP-complete problem on interval graphs", Proceedings of the IEEE International Symposium on Circuits and Systems (1979), 82-83.
- N. Deo, M. S. Krishnamoorthy and M. A. Langston, "Exact and approximate solutions for the gate matrix layout problem", IEEE Transactions on Computer-Aided Design 6(1) (1987), 79-84, doi:10.1109/TCAD.1987.1270248 (abstract: the problem "is known to be NP-complete").
- R. Govindan, M. A. Langston and S. Ramachandramurthi, "A practical approach to layout optimization", University of Tennessee Computer Science Technical Report CS-92-176 (1992), Section 3 (problem statement; "Since GML is NP-Complete [KF]").
