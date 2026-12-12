# The mean-field threshold of adaptive-contact SAIS is the inverse of `(κ̄ + 1)` times the nonlinear Perron–Frobenius eigenvalue

**The mean-field threshold of adaptive-contact SAIS is the inverse of `(κ̄ + 1)` times the
nonlinear Perron–Frobenius eigenvalue.** Let `ι` be a finite set of at least two nodes, `wS` and
`wA` matrices with nonnegative entries such that the two-layer network `(wS, wA)` is M-connected,
and `β > 0`, `κ ≥ 0`; write `κ̄ = κ / β` and `F = thresholdMap wS wA κ̄`. If `z` has positive
entries and `F z = μ • z`, and `τc` is such that `z' = τc (κ̄ + 1) F z'` for some `z'` with
positive entries, then `τc = 1 / ((κ̄ + 1) μ)`.

Derived here, not stated in the source: F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio,
IEEE Transactions on Network Science and Engineering 6 (2019), characterise `τc` by their
Theorem 6 (Eq. (8) has a solution `z ≻ 0`) and print `τc = 1 / ((κ̄ + 1)(z*ᵀ F(z*) - c))` in
their Corollary 1; the value without the shift `c` is ours.
