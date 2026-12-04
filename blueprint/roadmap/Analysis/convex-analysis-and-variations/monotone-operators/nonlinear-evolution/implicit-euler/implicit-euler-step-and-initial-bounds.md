# Contraction and step bounds for implicit Euler iterates

For any initial x,y and every i≥0, ||u_i^h(x)-u_i^h(y)||≤||x-y||. If x∈D(A) and a∈A(x), then ||u_i^h-u_(i-1)^h||≤h||a|| for i≥1 and ||u_i^h-x||≤ih||a||.

## Proof sketch

Iterate resolvent nonexpansiveness for the initial-data bound. Since J_h(x+ha)=x, the first displacement is at most h||a||. Applying J_h to consecutive iterates makes every later displacement no larger. Sum the step bounds for the distance from x.

## Depends on

- [Implicit Euler iterates of a monotone resolvent](implicit-euler-monotone-iterates.md)

## Proof depends on

- [Firm nonexpansiveness of a monotone resolvent](../../resolvents-and-yosida-approximations/resolvent-firm-nonexpansiveness.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), §1 equations(1.6)–(1.9), Theorems1.2–1.3, printed p.179; monotone/resolvent inputs to the explicit Euler deduction.
