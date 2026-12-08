# Partial-recursion approximation

For a real vector `u`, real square matrices `P` and `Q`
indexed by a finite type, a real vector `v`, a real number `λ` (the argument `lam`) and
`n, k, α : ℕ`,
`partialRecursionApprox u P Q v λ n k α = λⁿ ∑_{r=0}^{k} C(n - α, r) (u ⬝ D^r_k(α + r))`, where
`D^r_k` are the iterated backward differences of `F_k(i) = [yᵏ] (P̃ + y Q̃)ⁱ v` with `P̃ = λ⁻¹ P`
and `Q̃ = λ⁻¹ Q`.

This is the main term `P_{k,n}(α)` of Corollary 11 (with `n = ℓ - m`), corrected from the source's
printed coefficients: it uses the derived Newton coefficients `C(n - α, r)`, correcting the
misprinted `C(ℓ - m - α - k + j', k)` of the source.

## Sources

- G. Nuel and J.-G. Dumas, arXiv:1006.3246v4 (2012), Section 3, Corollary 11.
