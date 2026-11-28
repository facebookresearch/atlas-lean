# `(c, r)`-TREE PARKS PUZZLE is NP-complete for all positive integers `c` and `r`

For every `c r : ℕ` with `1 ≤ c` and `1 ≤ r`, the decision problem [`(c, r)`-TREE PARKS PUZZLE](parks-puzzle-dec.md) at `c r` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`(c, r)`-TREE PARKS PUZZLE belongs to NP for all positive integers `c` and `r`](parks-puzzle-mem-np.md), and [SAT reduces to `(c, r)`-TREE PARKS PUZZLE for all positive integers `c` and `r`](sat-dec-poly-many-one-red-parks-puzzle.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Parks Puzzle Dec](parks-puzzle-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`(c, r)`-TREE PARKS PUZZLE belongs to NP for all positive integers `c` and `r`](parks-puzzle-mem-np.md)
- [SAT reduces to `(c, r)`-TREE PARKS PUZZLE for all positive integers `c` and `r`](sat-dec-poly-many-one-red-parks-puzzle.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Minevich, Cunningham, Karan and Gyllinsky (2024), Theorem 2.
