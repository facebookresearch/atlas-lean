# A smoothing estimate gives a bounded analytic extension

A bounded C0 semigroup satisfying T(t)E⊂D(A) and ||AT(t)||≤C/t has a bounded analytic extension to some sector Σ_ψ with ψ>0.

## Proof sketch

First enlarge the smoothing bound to a positive C′≥max(1,C), retaining all hypotheses. Use the higher derivative bounds to form sum_(n≥0)(z-t)^n A^nT(t)/n! around every t>0. Since n^n/n!≤exp(n), choose δ≤min(1/2,1/(4eC′)); the series converges for |z-t|<δt, uniformly bounded by M+q/(1-q), q=eC′δ<1. Taylor remainders on the real interval vanish geometrically, so these functions agree with T there. On intersecting discs the scalar identity theorem after every dual functional glues the Banach-valued series. The union contains a positive sector. Identity continuation gives the complex semigroup law. Finally approximate x by T(h)x: uniform complex bounds and continuity at the positive point h show T(z)x→x as z→0.

## Depends on

- [Bounded analytic semigroups](bounded-analytic-semigroup.md)

## Proof depends on

- [Higher regularity from the first smoothing estimate](smoothing-semigroup-higher-regularity.md)
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../../Geometry/complex-and-symplectic-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md)
- [Continuous dual of a topological module](../../../../../Topology/topological-modules/dual-space.md)
- [Continuous semilinear maps into a complete codomain are complete](../../../bounded-operators/spaces-of-operators/continuous-linear-maps-complete.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version19 March2026, based on winter2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Theorem2.25, step5, printed pp.64–65.
