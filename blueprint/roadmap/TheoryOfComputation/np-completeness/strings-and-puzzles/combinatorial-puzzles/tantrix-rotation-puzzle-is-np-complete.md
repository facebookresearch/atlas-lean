# TANTRIX ROTATION PUZZLE is NP-complete

The decision problem [TANTRIX ROTATION PUZZLE](tantrix-rotation-puzzle-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TANTRIX ROTATION PUZZLE belongs to NP](tantrix-rotation-puzzle-mem-np.md), and [SAT reduces to TANTRIX ROTATION PUZZLE](sat-dec-poly-many-one-red-tantrix-rotati.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Tantrix Rotation Puzzle Dec](tantrix-rotation-puzzle-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TANTRIX ROTATION PUZZLE belongs to NP](tantrix-rotation-puzzle-mem-np.md)
- [SAT reduces to TANTRIX ROTATION PUZZLE](sat-dec-poly-many-one-red-tantrix-rotati.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Holzer and Holzer (2004); definitions as recalled by Baumeister and Rothe (2009).
