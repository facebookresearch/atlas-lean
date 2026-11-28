# OPTIMAL TILE SALVAGE is NP-complete for every fixed `x × y` rectangle other than `1 × 1` and `1 × 2`

For every `x y : ℕ` with `1 ≤ x` and `x ≤ y` and `(x, y) ≠ (1, 1) ∧ (x, y) ≠ (1, 2)`, the decision problem [OPTIMAL TILE SALVAGE](optimal-tile-salvage-dec.md) at `x y` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OPTIMAL TILE SALVAGE belongs to NP for every fixed `x × y` rectangle other than `1 × 1` and `1 × 2`](optimal-tile-salvage-mem-np.md), and [SAT reduces to OPTIMAL TILE SALVAGE for every fixed `x × y` rectangle other than `1 × 1` and `1 × 2`](sat-dec-poly-many-one-red-optimal-tile-s.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Optimal Tile Salvage Dec](optimal-tile-salvage-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [OPTIMAL TILE SALVAGE belongs to NP for every fixed `x × y` rectangle other than `1 × 1` and `1 × 2`](optimal-tile-salvage-mem-np.md)
- [SAT reduces to OPTIMAL TILE SALVAGE for every fixed `x × y` rectangle other than `1 × 1` and `1 × 2`](sat-dec-poly-many-one-red-optimal-tile-s.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Berman, Johnson, Leighton, Shor and Snyder (1990), Section 4.
