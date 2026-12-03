# Uniform convergence of implicit Euler time interpolants

For x∈D(A), define U_h(t)x=u_floor(t/h)^h. On every0≤t≤T these maps converge uniformly as h→0 to a continuous curve S(t)x in closure D(A). If a∈A(x), then ||S(t)x-S(s)x||≤||a|| |t-s|.

## Proof sketch

For i=floor(t/h),j=floor(t/k), the grid estimate is bounded uniformly by ||a||sqrt((h+k)²+T(h+k)). Hence the interpolants are uniformly Cauchy and completeness gives their pointwise limit with uniform convergence. The time step bound gives ||U_h(t)x-U_h(s)x||≤||a||(|t-s|+h); pass to the limit for Lipschitz continuity. Positive-time iterates lie in D(A), so the limit is in its closure, including S(0)x=x.

## Depends on

- [Implicit Euler iterates of a monotone resolvent](implicit-euler-monotone-iterates.md)

## Proof depends on

- [A quantitative estimate between two implicit Euler grids](implicit-euler-two-grid-estimate.md)
- [Contraction and step bounds for implicit Euler iterates](implicit-euler-step-and-initial-bounds.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), §1 equations(1.6)–(1.9), Theorems1.2–1.3, printed p.179; monotone/resolvent inputs to the explicit Euler deduction.
