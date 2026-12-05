# A convex boundary admits a nonzero supporting functional

For real normed Z and convex C⊂Z with nonempty interior, 0∉C and 0∈closure C, there is a nonzero continuous real linear functional Φ with Φ(c)≥0 for every c∈C.

## Proof sketch

Separate the open convex interior of C from{0} by the existing Hahn–Banach theorem, and negate the separator. It is strictly positive on the nonempty interior, hence nonzero. Every c∈C lies in the closure of that interior: interpolate c with an interior point, whose small ball remains inside the convex set. Continuity extends the nonnegative inequality to all C.

## Depends on

- [Continuous dual of a topological module](../../../../../Topology/topological-modules/dual-space.md)

## Proof depends on

- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)

## Sources

- Mathlib, fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean), geometric_hahn_banach_open and geometric_hahn_banach_open_point, full proofs, lines89–130.
