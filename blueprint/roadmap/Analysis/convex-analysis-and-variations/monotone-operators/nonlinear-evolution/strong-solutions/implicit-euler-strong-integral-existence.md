# Existence of a strong integral monotone evolution

For x∈D(A), a0∈A(x) and every finite T>0, the Euler-limit curve S(t)x is a strong integral solution with some a∈L-infinity(0,T;H), ||a(t)||≤||a0|| almost everywhere.

## Proof sketch

Linearly interpolate the Euler nodes and set a_h to the negative slope on each cell; its right endpoint v_h satisfies a_h(t)∈A(v_h(t)). Step bounds give ||a_h||∞≤||a0|| and the affine interpolant differs from the step interpolant by at most h||a0||, so both converge uniformly to S(t)x. The slopes are bounded in the Hilbert L² space, hence have a weakly convergent subnet a. The pointwise bound survives because C_M is weakly closed. The maximal L² graph lift and its bounded strong-weak graph closure put a(t) in A(S(t)x) almost everywhere. For fixed t, test weak L² convergence against each constant vector times the indicator of [0,t]; passing the exact Euler integral identity gives S(t)x=x-integral_0^t a. This is the required solution.

## Depends on

- [Strong integral solutions of a monotone inclusion](strong-monotone-integral-solution.md)
- [A maximal monotone graph generates a nonlinear contraction semigroup](../implicit-euler/maximal-monotone-nonlinear-semigroup.md)

## Proof depends on

- [Contraction and step bounds for implicit Euler iterates](../implicit-euler/implicit-euler-step-and-initial-bounds.md)
- [Bounded Hilbert nets have weak cluster limits](bounded-hilbert-net-weak-cluster.md)
- [Inner product on Bochner L2](../../../../../MeasureTheory/lp-spaces/l-two-inner-products/inner-product-on-l-two.md)
- [The maximal monotone graph lifted to finite-measure L2](maximal-monotone-bochner-l2-lift.md)
- [A pointwise norm bound is weakly closed in L2](l2-uniform-pointwise-bound-weak-closed.md)
- [Bounded strong-weak limits stay in a maximal monotone graph](../../graphs-and-maximality/bounded-strong-weak-graph-closedness.md)
- [$L^p$ is complete for $1 \le p \le \infty$](../../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), §1 equations(1.6)–(1.8) and Theorem1.2, printed p.179; read graph/maximality/resolvent inputs to the explicit strong-evolution deduction.
