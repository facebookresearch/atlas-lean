# SNAKE CUBE is NP-complete

The decision problem SNAKE CUBE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SNAKE CUBE belongs to NP](snake-cube-mem-np.md), and [SAT reduces to SNAKE CUBE](sat-dec-poly-many-one-red-snake-cube.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Snake Cube Dec](snake-cube-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SNAKE CUBE belongs to NP](snake-cube-mem-np.md)
- [SAT reduces to SNAKE CUBE](sat-dec-poly-many-one-red-snake-cube.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Z. Abel, E. D. Demaine, M. L. Demaine, S. Eisenstat, J. Lynch and T. B. Schardl, "Finding a Hamiltonian path in a cube with specified turns is hard", Journal of Information Processing 21(3) (2013), 368-377, doi:10.2197/ipsjjip.21.368.
