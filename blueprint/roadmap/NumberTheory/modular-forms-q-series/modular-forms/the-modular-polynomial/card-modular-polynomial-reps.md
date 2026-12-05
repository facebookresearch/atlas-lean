# `#C_N = ψ(N)`

For `N > 0`, the number of elements of `C_N` is the Dedekind psi value
`ψ(N) = N ∏_{p ∣ N} (1 + 1/p)` (`ArithmeticFunction.dedekindPsi`): it is the index of `Γ₀(N)`
(`WLight.index_gamma0_eq_card_modularPolynomialReps`), which is `ψ(N)` by
`ModularCurve.Gamma0_index`.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 19, Theorem 19.14, p. 6, for the degree `n := [Γ(1) : Γ0(N)]`; the closed form `ψ(N)` is not stated in that lecture.
