# Slashing by `Γ₀(M)` preserves cusp forms on `Γ₁(M)`

For a cusp form `f` of weight `k` on
`Γ₁(M)` and `γ ∈ Γ₀(M)`, the function `f ∣[k] γ` is again a cusp form of weight `k` on
`Γ₁(M)`. It is a cusp form for the conjugate group `γ⁻¹ Γ₁(M) γ` (Mathlib's `CuspForm.translate`),
which is `Γ₁(M)` again, as `Γ₁(M)` is normal in `Γ₀(M)` (`conj_mem_Gamma1_of_mem_Gamma0`).

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, §1.4, p. 508 (the operators `R_d`), and W. A. Stein, *Explicitly Computing Modular Forms* (2006 draft of *Modular Forms, a Computational Approach*), §9.1, Lemma 9.1 and the paragraph before it, pp. 157–158, for modular forms.
