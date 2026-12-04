# The two-grid distance recurrence

For steps h,k>0 from the same initial x, let d_(i,j)=||u_i^h-u_j^k||. For i,j≥1, d_(i,j)≤$[k/(h+k)]$d_(i-1,j)+$[h/(h+k)]$d_(i,j-1).

## Proof sketch

Use norm accretivity of the two graph pairs with parameter hk/(h+k). Their shifted difference is exactly $[k/(h+k)]$(u_(i-1)^h-u_j^k)+$[h/(h+k)]$(u_i^h-u_(j-1)^k). The triangle inequality gives the recurrence.

## Depends on

- [Implicit Euler iterates of a monotone resolvent](implicit-euler-monotone-iterates.md)

## Proof depends on

- [Hilbert monotonicity as a norm inequality](../../graphs-and-maximality/hilbert-monotonicity-norm-accretivity.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), §1 equations(1.6)–(1.9), Theorems1.2–1.3, printed p.179; monotone/resolvent inputs to the explicit Euler deduction.
