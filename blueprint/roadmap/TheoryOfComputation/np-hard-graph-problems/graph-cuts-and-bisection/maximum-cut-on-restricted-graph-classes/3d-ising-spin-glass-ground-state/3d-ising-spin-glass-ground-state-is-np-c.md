# 3D ISING SPIN GLASS GROUND STATE is NP-complete

The decision problem [3D ISING SPIN GLASS GROUND STATE](three-dimensional-ising-spin-glass-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3D ISING SPIN GLASS GROUND STATE belongs to NP](three-dimensional-ising-spin-glass-mem-n.md), and [SAT reduces to 3D ISING SPIN GLASS GROUND STATE](sat-dec-poly-many-one-red-three-dimensio.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Three Dimensional Ising Spin Glass Dec](three-dimensional-ising-spin-glass-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3D ISING SPIN GLASS GROUND STATE belongs to NP](three-dimensional-ising-spin-glass-mem-n.md)
- [SAT reduces to 3D ISING SPIN GLASS GROUND STATE](sat-dec-poly-many-one-red-three-dimensio.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- F. Barahona, "On the computational complexity of Ising spin glass models", Journal of Physics A: Mathematical and General 15 (1982), 3241-3253, doi:10.1088/0305-4470/15/10/028.
