# Subtyping judgment of `D_{<:}`

`Subtyping Γ S U` (`Γ ⊢ S <: U`) and
`Typing Γ t T` (`Γ ⊢ t : T`) are defined together as the least relations closed under
the following rules.

* Top: `Γ ⊢ T <: ⊤`.
* Bot: `Γ ⊢ ⊥ <: T`.
* Refl: `Γ ⊢ T <: T`.
* Bnd: from `Γ ⊢ S₂ <: S₁` and `Γ ⊢ U₁ <: U₂`,
  `Γ ⊢ {A : S₁ .. U₁} <: {A : S₂ .. U₂}`.
* All: from `Γ ⊢ S₂ <: S₁` and `Γ; x : S₂ ⊢ U₁ <: U₂`,
  `Γ ⊢ ∀(x : S₁) U₁ <: ∀(x : S₂) U₂`.
* Sel1: from `Γ ⊢ x : {A : S .. U}`, `Γ ⊢ S <: x.A`.
* Sel2: from `Γ ⊢ x : {A : S .. U}`, `Γ ⊢ x.A <: U`.
* Trans: from `Γ ⊢ S <: T` and `Γ ⊢ T <: U`, `Γ ⊢ S <: U`.
