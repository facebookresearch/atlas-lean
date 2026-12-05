# A maximal monotone graph generates a nonlinear contraction semigroup

For maximal monotone A⊂H×H, the implicit Euler limits S(t) form a nonlinear contraction semigroup on closure D(A).

## Proof sketch

Initial continuity, invariance of the closed domain and nonexpansiveness are already proved. For x∈D(A), the exponents floor((t+s)/h) and floor(t/h)+floor(s/h) differ by at most1; the resulting iterate difference is at most h||a||. Compare U_h(t)U_h(s)x with U_h(t)S(s)x using initial-data contraction, then pass to the Euler limit for the fixed initial S(s)x. This gives S(t+s)x=S(t)S(s)x. Extend the identity to closure D(A) by density and contraction.

## Depends on

- [Nonlinear contraction semigroups on closed sets](nonlinear-contraction-semigroup.md)
- [Extension of the Euler limit to the closed domain](implicit-euler-closed-domain-extension.md)

## Proof depends on

- [Contraction and step bounds for implicit Euler iterates](implicit-euler-step-and-initial-bounds.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), §1 equations(1.6)–(1.9), Theorems1.2–1.3, printed p.179; monotone/resolvent inputs to the explicit Euler deduction.
