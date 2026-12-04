# Banach–Steinhaus for barrelled locally convex spaces

Let E be a seminorm-barrelled topological vector space over R or C and F a locally convex space. A family of continuous linear maps u_i:E→F is equicontinuous if {u_i(x):i} is von Neumann bounded for every x∈E.

## Proof sketch

For a continuous seminorm q on F, the finite-valued supremum x↦sup_i q(u_i(x)) is a lower semicontinuous seminorm. Barrelledness makes it continuous, giving the uniform q-bound on one zero-neighborhood. Finite intersections give the required neighborhood for any basic neighborhood in F.

## Depends on

- [The seminorm criterion for barrelledness](seminorm-barrelled-space.md)
- [Equicontinuity of a linear family](equicontinuous-linear-family.md)
- [Von Neumann bounded subsets](../foundations/von-neumann-bounded-set.md)
- [Locally convex spaces over the real or complex field](../foundations/locally-convex-space.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Barrelled.lean), WithSeminorms.banach_steinhaus, lines164–178; PolynormableSpace.banach_steinhaus, lines192–199.
