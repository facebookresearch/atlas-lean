# YIN-YANG is NP-complete

The decision problem YIN-YANG belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [YIN-YANG belongs to NP](yin-yang-mem-np.md), and [SAT reduces to YIN-YANG](sat-dec-poly-many-one-red-yin-yang.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Yin Yang Dec](yin-yang-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [YIN-YANG belongs to NP](yin-yang-mem-np.md)
- [SAT reduces to YIN-YANG](sat-dec-poly-many-one-red-yin-yang.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. D. Demaine, J. Lynch, M. Rudoy and Y. Uno, "Yin-Yang puzzles are NP-complete", Proceedings of the 33rd Canadian Conference on Computational Geometry (CCCG 2021), arXiv:2106.15585.
