# The nonlinear implicit-Euler exponential formula

For every x∈closure D(A), S(t)x=lim_(n→infinity)J_(t/n)^n x uniformly on compact real-time intervals, with the value at t=0 defined as x. If x∈D(A), a∈A(x) and0≤t≤T, the error is at most t||a||/sqrt(n).

## Proof sketch

For t>0 compare h=t/n with an arbitrary k→0 at time t. In the grid estimate, ih=t and j=floor(t/k), so the squared majorant is at most k²+tk+t²/n. Passing k→0 yields t||a||/sqrt(n). This is uniform for t≤T, and the zero-time values agree. Initial-data contraction and approximation from D(A) give uniform convergence for every point in the closed domain.

## Depends on

- [A maximal monotone graph generates a nonlinear contraction semigroup](maximal-monotone-nonlinear-semigroup.md)

## Proof depends on

- [A quantitative estimate between two implicit Euler grids](implicit-euler-two-grid-estimate.md)
- [Extension of the Euler limit to the closed domain](implicit-euler-closed-domain-extension.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), §1 equations(1.6)–(1.9), Theorems1.2–1.3, printed p.179; monotone/resolvent inputs to the explicit Euler deduction.
