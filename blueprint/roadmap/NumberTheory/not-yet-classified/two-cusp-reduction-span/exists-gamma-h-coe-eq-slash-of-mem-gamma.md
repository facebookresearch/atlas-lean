# Slashing by `Γ₀(M)` preserves cusp forms on `Γ_H`

For a subgroup `H` of `(ZMod M)ˣ`, a cusp
form `f` of weight `k` for `GammaH M H` and `σ ∈ Γ₀(M)`, the function `f ∣[k] σ` is again a cusp
form of weight `k` for `GammaH M H`. It is a cusp form for the conjugate group `σ⁻¹ Γ_H σ`
(Mathlib's `CuspForm.translate`), which is `GammaH M H` again, as `GammaH M H` is normal in
`Gamma0 M`.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, §1.4, p. 508, and W. A. Stein, *Explicitly Computing Modular Forms* (2006 draft of *Modular Forms, a Computational Approach*), §9.1, Lemma 9.1 and the paragraph before it, pp. 157–158, for `Γ₁(N)` and modular forms.
