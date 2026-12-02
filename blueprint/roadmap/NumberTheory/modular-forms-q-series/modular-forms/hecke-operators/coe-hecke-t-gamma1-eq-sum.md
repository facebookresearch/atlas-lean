# The Hecke operator `T_p` on cusp forms on `Γ₁(N)` as a sum over cosets

Let `p` be a prime
not dividing `N` and `f` a cusp form of weight `k` on `Γ₁(N)`. For every finite set `t` of
representatives of the right cosets of `Γ₁(N)` in `Δ_p`, the set of integral matrices of
determinant `p` congruent to `(1 *; 0 p)` modulo `N`, viewed in `GL₂(ℝ)`, the operator `T_p` of
`CuspForm.heckeT` for `Γ₁(N)` is `f ∣ T_p = ∑_{δ ∈ t} f ∣[k] δ`. In particular, for `σ ∈ Γ₀(N)`
with lower right entry congruent to `p`, `f ∣ T_p = ∑_{a ∈ heckeCosetRepsGamma1 p σ} f ∣[k] a`,
which `sum_heckeCosetRepsGamma1` writes as `∑_{j < p} f ∣[k] (1 j; 0 p) + f ∣[k] σ (p 0; 0 1)`.
So the sum does not depend on the representatives, and is a cusp form on `Γ₁(N)`, linear in `f`.

## Sources

- W. A. Stein, *Explicitly Computing Modular Forms*, §8.5, p. 137: `T_n(f) = ∑_{γ ∈ R_n} f[γ]_k` for a set `R_n` of representatives of `Γ₁(N) \ Δ_n` from Lemma 8.6, with `f[γ]_k = det(γ)^(k-1) (cz + d)^(-k) f(γ z)`, Mathlib's slash action.
