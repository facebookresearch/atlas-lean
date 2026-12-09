# Is Gamma0 Newform

Normalized newforms of weight two on `Γ₀(N)`: for `N ≥ 1`, a cusp form `f = ∑ aₙ qⁿ` of
weight `2` on `Γ₀(N)` is a normalized newform when it lies in the new subspace
(`CuspForm.newSubmoduleGamma0`), `a₁ = 1`, and `T_ℓ f = a_ℓ f` for every prime `ℓ ∤ N`
(`CuspForm.heckeTLin`). Here `aₙ` is `ModularFormClass.qCoeff f n`.
