# The gauge of an absorbing disk

A disk D is a nonempty convex balanced set, equivalently a convex balanced set containing0. If D absorbs every point of E, its gauge is p_D(x)=inf{t>0:x∈tD}. It is a finite seminorm. If D is also closed in a Hausdorff locally convex space, D={x:p_D(x)≤1}; in that case p_D is lower semicontinuous.

## Construction

Convexity proves subadditivity and balancedness proves absolute homogeneity. For a closed disk, approach the gauge from above and use x/t→x at t↓1 to identify its closed unit ball. All nonnegative sublevel sets are closed dilates, and the zero sublevel is their intersection.

## Depends on

- [Locally convex spaces over the real or complex field](locally-convex-space.md)

## Sources

- Alexandre Grothendieck, Produits tensoriels topologiques et espaces nucléaires, Memoirs of the American Mathematical Society 16 (1955), fourth printing 1966 — [source edition](https://webusers.imj-prg.fr/~leila.schneps/grothendieckcircle/PTT.pdf), Introduction III.1, p.7, gauges and normed disk spaces.
- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Gauge.lean), gauge, gauge_add_le, gauge_smul, setOfPred_gauge_le_eq and lower-semicontinuity consequences.
