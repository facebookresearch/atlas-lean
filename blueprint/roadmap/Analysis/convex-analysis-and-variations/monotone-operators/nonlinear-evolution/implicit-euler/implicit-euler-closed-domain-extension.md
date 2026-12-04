# Extension of the Euler limit to the closed domain

The Euler limit extends to every x∈closure D(A). Uniform convergence on compact time intervals holds there, and ||S(t)x-S(t)y||≤||x-y|| for all x,y in that closed domain.

## Proof sketch

Choose x_n∈D(A) with x_n→x. Contraction in the initial data makes both U_h(t)x_n and their limits S(t)x_n uniformly Cauchy in n. Completeness and a three-term approximation give the limiting curve for x and uniform Euler convergence. Uniform limits of the continuous curves S(t)x_n are continuous, and the contraction inequality passes to the limit.

## Depends on

- [Uniform convergence of implicit Euler time interpolants](implicit-euler-uniform-time-limit.md)

## Proof depends on

- [Contraction and step bounds for implicit Euler iterates](implicit-euler-step-and-initial-bounds.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), §1 equations(1.6)–(1.9), Theorems1.2–1.3, printed p.179; monotone/resolvent inputs to the explicit Euler deduction.
