# Values of a maximal monotone relation are closed and convex

For a maximal monotone A⊂E×E* and every x∈E, A(x) is a norm-closed convex subset of E*. It may be empty outside D(A).

## Proof sketch

By the maximal graph test, A(x) is the intersection over (y,b)∈A of the halfspaces {a:⟨a,x-y⟩≥⟨b,x-y⟩}. Evaluation at a fixed vector is continuous for the dual operator norm and real linear. Each halfspace is closed and convex, as is their intersection.

## Depends on

- [Maximality of a monotone relation](maximal-monotone-dual-relation.md)
- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), Equation(1.6), printed p.179; closed-convex-value deduction from its displayed graph characterization.
