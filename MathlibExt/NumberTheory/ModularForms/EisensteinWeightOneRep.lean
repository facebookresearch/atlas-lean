/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.TheoremFourOne
public import MathlibExt.NumberTheory.DirichletCharacter.GaloisCharacter

/-!
# The Galois representation of a weight-one form that is not a cusp form

* `MetaMathlibExt.DeligneSerre41.exists_galoisRep_of_not_cuspForm`: a weight-one eigenform that is
  not a cusp form has a reducible Galois representation with Frobenius traces `a_p` and
  determinants `ε(p)`, assuming Hecke's description of its eigenvalues
  (`EisensteinEigenvaluesWeightOne`). The proof chooses `ρ = diagRep χ₁ χ₂`.
-/

@[expose] public section

open CongruenceSubgroup ModularFormClass Matrix

namespace MetaMathlibExt.DeligneSerre41

local notation "GQ" => AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

/-- **Eigenvalues of a weight-one Eisenstein eigenform** (Hecke), as an explicit hypothesis: if a
nonzero form `f` of type `(1, ε)` on `Γ₁(N)`, an eigenvector of the `T_p`, `p ∤ N`, with eigenvalues
`a p`, is not a cusp form, then there are Dirichlet characters `χ₁`, `χ₂` mod `N` with
`χ₁ χ₂ = ε` and `a p = χ₁(p) + χ₂(p)` for every prime `p ∤ N`. The Eisenstein part of `f` in the
decomposition of §1.9 of Deligne–Serre is nonzero and, the projection commuting with the `T_p`, an
eigenvector with the same eigenvalues; Deligne and Serre take its eigenvalues from Hecke. The
weight-one Eisenstein series and this decomposition are not in Lean.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §1.9, p. 510, and §8.1, p. 525 ("Si f est une série d'Eisenstein, il existe des
caractères χ₁ et χ₂ de (Z/NZ)* tels que χ₁.χ₂ = ε et que a_p = χ₁(p) + χ₂(p) pour p ∤ N"). -/
def EisensteinEigenvaluesWeightOne : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : DirichletCharacter ℂ N) (f : ModularForm (Gamma1 N) 1), f ≠ 0 →
    ModularForm.HasNebentypus ε f → ∀ a : ℕ → ℂ,
    (∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n) →
    (¬∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) →
    ∃ χ₁ χ₂ : DirichletCharacter ℂ N, χ₁ * χ₂ = ε ∧
      ∀ p : ℕ, p.Prime → ¬p ∣ N → a p = χ₁ (p : ZMod N) + χ₂ (p : ZMod N)

variable {N : ℕ} [NeZero N]

-- The mod-`N` cyclotomic character of `Gal(ℚ̄/ℚ)`, as in `DirichletGalois`.
local notation "κ" => MonoidHom.comp (modularCyclotomicCharacter (AlgebraicClosure ℚ)
  (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) N))
  (MulSemiringAction.toRingAut GQ (AlgebraicClosure ℚ))

/-- The diagonal representation `χ₁ ⊕ χ₂` of `Gal(ℚ̄/ℚ)`, through the action on the `N`-th roots of
unity. -/
noncomputable def diagRep (χ₁ χ₂ : DirichletCharacter ℂ N) : GQ →* GL (Fin 2) ℂ :=
  (Units.map (Matrix.diagonalRingHom (Fin 2) ℂ).toMonoidHom).comp
    (MulEquiv.piUnits.symm.toMonoidHom.comp
      (MonoidHom.pi ![χ₁.toUnitHom.comp κ, χ₂.toUnitHom.comp κ]))

/-- The matrix of `diagRep χ₁ χ₂ σ` is diagonal, with entries `χ₁(κ_N(σ))` and `χ₂(κ_N(σ))`, where
`κ_N(σ)` describes the action of `σ` on the `N`-th roots of unity. -/
theorem coe_diagRep (χ₁ χ₂ : DirichletCharacter ℂ N) (σ : GQ) :
    (diagRep χ₁ χ₂ σ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![(χ₁.toUnitHom.comp κ σ : ℂ), (χ₂.toUnitHom.comp κ σ : ℂ)] := by
  ext i i'
  fin_cases i <;> fin_cases i' <;> rfl

/-- **Théorème 4.1 of Deligne–Serre for a form that is not a cusp form.** Assume Hecke's
description of the eigenvalues (`EisensteinEigenvaluesWeightOne`). Let `f ≠ 0` be a form of type
`(1, ε)` on `Γ₁(N)` that is an eigenvector of the `T_p`, `p ∤ N`, with eigenvalues `a p`, and is not
a cusp form. Then there is a continuous representation `ρ : Gal(ℚ̄/ℚ) → GL₂(ℂ)` with finite image,
trivial on the inertia groups at the primes `p ∤ N`, with `Tr ρ(σ) = a p` and `det ρ(σ) = ε(p)` for
every arithmetic Frobenius element `σ` at a maximal ideal of `Z̄` over `p ∤ N`, and reducible: some
nonzero vector is an eigenvector of every `ρ(σ)`.

The proof chooses `ρ = diagRep χ₁ χ₂`, the sum of the characters of `Gal(ℚ̄/ℚ)` given by the
Dirichlet characters `χ₁`, `χ₂` of `EisensteinEigenvaluesWeightOne` through the action on the
`N`-th roots of unity (`DirichletGalois.dirichletCharacter_comp_kappa`); the conclusion records only
the properties of `ρ` above, not this identification. For an Eisenstein series, Deligne–Serre §8.1
(p. 525) takes `ρ = χ₁ ⊕ χ₂`, for characters `χ₁`, `χ₂` of `(ℤ/Nℤ)*` with `χ₁χ₂ = ε` and
`a_p = χ₁(p) + χ₂(p)` for `p ∤ N`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.1, p. 525, and Remarque 4.4, p. 514. -/
theorem exists_galoisRep_of_not_cuspForm (hE : EisensteinEigenvaluesWeightOne)
    (ε : DirichletCharacter ℂ N) (f : ModularForm (Gamma1 N) 1) (hf : f ≠ 0)
    (hfε : ModularForm.HasNebentypus ε f) (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n)
    (hnc : ¬∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) :
    ∃ ρ : GQ →* GL (Fin 2) ℂ,
      Continuous ρ ∧ (Set.range ρ).Finite ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} →
          (∀ σ ∈ 𝔭.inertia GQ, ρ σ = 1) ∧
          ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
            (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).trace = a p ∧
              (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).det = ε (p : ZMod N)) ∧
      ¬∀ w : Fin 2 → ℂ, w ≠ 0 →
        ∃ σ : GQ, ∀ c : ℂ, (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).mulVec w ≠ c • w := by
  classical
  obtain ⟨χ₁, χ₂, hχ, haχ⟩ := hE N ε f hf hfε a ha hnc
  have hD := fun χ : DirichletCharacter ℂ N ↦
    DirichletGalois.dirichletCharacter_comp_kappa (L := AlgebraicClosure ℚ) χ
  -- the characters have open kernels
  have hopen : ∀ χ : DirichletCharacter ℂ N, IsOpen ((χ.toUnitHom.comp κ).ker : Set GQ) :=
    fun χ ↦ by
      have hc := (hD χ).2.2.1
      let : TopologicalSpace ℂ := ⊥
      have : DiscreteTopology ℂ := ⟨rfl⟩
      have h1 := hc.isOpen_preimage {1} (isOpen_discrete _)
      convert h1 using 1
      ext σ
      simp [MonoidHom.mem_ker, Units.ext_iff]
  have hker : (χ₁.toUnitHom.comp κ).ker ⊓ (χ₂.toUnitHom.comp κ).ker ≤ (diagRep χ₁ χ₂).ker :=
    fun σ hσ ↦ by
      obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hσ
      rw [MonoidHom.mem_ker] at h1 h2 ⊢
      refine Units.ext ?_
      rw [coe_diagRep, h1, h2, Units.val_one, Units.val_one]
      ext i i'
      fin_cases i <;> fin_cases i' <;> simp
  have hρopen : IsOpen ((diagRep χ₁ χ₂).ker : Set GQ) :=
    Subgroup.isOpen_mono hker (by rw [Subgroup.coe_inf]; exact (hopen χ₁).inter (hopen χ₂))
  obtain ⟨hcont, hfin⟩ :=
    WeightOneGaloisBridges.continuous_and_finite_of_isOpen_ker (diagRep χ₁ χ₂) hρopen
  refine ⟨diagRep χ₁ χ₂, hcont, hfin, fun p hp hpN 𝔭 h𝔭 hp𝔭 ↦ ?_, ?_⟩
  · have hp𝔭' : (p : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ 𝔭 := by
      have h1 : (p : ℤ) ∈ 𝔭.under ℤ := hp𝔭 ▸ Ideal.mem_span_singleton_self _
      rw [Ideal.under, Ideal.mem_comap] at h1
      simpa using h1
    obtain ⟨hin₁, hfr₁⟩ := (hD χ₁).2.2.2 p hp hpN 𝔭 h𝔭 hp𝔭'
    obtain ⟨hin₂, hfr₂⟩ := (hD χ₂).2.2.2 p hp hpN 𝔭 h𝔭 hp𝔭'
    refine ⟨fun σ hσ ↦ hker ⟨hin₁ hσ, hin₂ hσ⟩, fun σ hσ ↦ ?_⟩
    rw [coe_diagRep, Matrix.trace_diagonal, Matrix.det_diagonal, Fin.sum_univ_two,
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hfr₁ σ hσ, hfr₂ σ hσ, ← haχ p hp hpN, ← hχ, MulChar.mul_apply]
    exact ⟨rfl, rfl⟩
  · intro h
    obtain ⟨σ, hσ⟩ := h (Pi.single 0 1) (by simp)
    refine hσ ((χ₁.toUnitHom.comp κ σ : ℂˣ) : ℂ) ?_
    rw [coe_diagRep]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Matrix.diagonal]

end MetaMathlibExt.DeligneSerre41
