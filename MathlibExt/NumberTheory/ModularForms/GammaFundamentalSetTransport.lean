/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.GammaFundamentalSet

/-!
# Moving integrals between fundamental sets of conjugate subgroups

For a finite-index subgroup `Γ` of `SL(2, ℤ)` containing `-1`, the fundamental set
`gammaFundamentalSet Γ` is a fundamental domain, for the hyperbolic measure, of the quotient of `Γ`
by the elements acting trivially on `ℍ`
(`GammaFundamentalSet.isFundamentalDomain_gammaFundamentalSet`). If `α ∈ GL(2, ℝ)` conjugates `Γ₂`
onto `Γ₁`, then `α` carries the fundamental set of `Γ₂` to another fundamental domain for `Γ₁`, so
the integral of a `Γ₁`-invariant function over the fundamental set of `Γ₁` is the integral of
`φ (α • ·)` over that of `Γ₂` (`setIntegral_gammaFundamentalSet_comp_smul`).
-/

@[expose] public section

open UpperHalfPlane MeasureTheory
open scoped MatrixGroups Modular Pointwise

namespace GammaFundamentalSet

-- `SL(2, ℤ)` is countable.
theorem countable_SL : Countable SL(2, ℤ) :=
  Function.Injective.countable (β := Fin 2 → Fin 2 → ℤ)
    (f := fun g : SL(2, ℤ) => fun i j => (g : Matrix (Fin 2) (Fin 2) ℤ) i j)
    fun _ _ h => Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)

-- The effective quotient `Γ / (elements acting trivially)`, acting on `ℍ`.
abbrev Eff (Γ : Subgroup SL(2, ℤ)) : Type := Γ ⧸ (MulAction.toPermHom Γ ℍ).ker

noncomputable instance (Γ : Subgroup SL(2, ℤ)) : MulAction (Eff Γ) ℍ :=
  MulAction.compHom ℍ (QuotientGroup.kerLift (MulAction.toPermHom Γ ℍ))

theorem mk_smul {Γ : Subgroup SL(2, ℤ)} (γ : Γ) (τ : ℍ) :
    (QuotientGroup.mk γ : Eff Γ) • τ = (γ : SL(2, ℤ)) • τ :=
  rfl

theorem mk_eq_one_iff {Γ : Subgroup SL(2, ℤ)} (γ : Γ) :
    (QuotientGroup.mk γ : Eff Γ) = 1 ↔ ∀ τ : ℍ, (γ : SL(2, ℤ)) • τ = τ := by
  rw [QuotientGroup.eq_one_iff, MonoidHom.mem_ker, Equiv.Perm.ext_iff]
  rfl

instance (Γ : Subgroup SL(2, ℤ)) : Countable (Eff Γ) := by
  have := countable_SL
  exact Quotient.countable

instance (Γ : Subgroup SL(2, ℤ)) : MeasurableConstSMul (Eff Γ) ℍ where
  measurable_const_smul q := by
    induction q using QuotientGroup.induction_on with
    | H γ =>
      change Measurable fun τ : ℍ => (γ : SL(2, ℤ)) • τ
      exact (continuous_const_smul _).measurable

instance (Γ : Subgroup SL(2, ℤ)) : SMulInvariantMeasure (Eff Γ) ℍ volume where
  measure_preimage_smul q s _ := by
    induction q using QuotientGroup.induction_on with
    | H γ =>
      change volume ((fun τ : ℍ => (γ : SL(2, ℤ)) • τ) ⁻¹' s) = volume s
      exact measure_preimage_smul _ _ _

-- A set is a fundamental domain for the effective quotient when its `Γ`-translates cover `ℍ`
-- and the translate by each element acting nontrivially meets it in a null set.
theorem isFundamentalDomain_eff {Γ : Subgroup SL(2, ℤ)} {s : Set ℍ}
    (hs : NullMeasurableSet s) (hcov : ∀ τ, ∃ γ ∈ Γ, γ • τ ∈ s)
    (hdisj : ∀ γ ∈ Γ, (∃ τ : ℍ, γ • τ ≠ τ) → AEDisjoint volume (γ • s) s) :
    IsFundamentalDomain (Eff Γ) s := by
  refine IsFundamentalDomain.mk'' hs (Filter.Eventually.of_forall fun τ => ?_) (fun q hq => ?_)
    (fun q => (measurePreserving_smul q volume).quasiMeasurePreserving)
  · obtain ⟨γ, hγ, h⟩ := hcov τ
    exact ⟨QuotientGroup.mk ⟨γ, hγ⟩, h⟩
  · induction q using QuotientGroup.induction_on with
    | H γ =>
      have hne : ∃ τ : ℍ, (γ : SL(2, ℤ)) • τ ≠ τ := by
        by_contra h
        push Not at h
        exact hq ((mk_eq_one_iff γ).mpr h)
      have := hdisj γ γ.2 hne
      have hset : (QuotientGroup.mk γ : Eff Γ) • s = (γ : SL(2, ℤ)) • s := by
        ext τ
        simp only [Set.mem_smul_set]
        rfl
      rw [hset]
      exact this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem measurableSet_gammaFundamentalSet (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    MeasurableSet (gammaFundamentalSet Γ) := by
  have : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  exact MeasurableSet.iUnion fun q => ModularGroup.measurableSet_smul_fd _

theorem exists_smul_mem_gammaFundamentalSet (Γ : Subgroup SL(2, ℤ)) (τ : ℍ) :
    ∃ γ ∈ Γ, γ • τ ∈ gammaFundamentalSet Γ := by
  obtain ⟨h, hh⟩ := ModularGroup.exists_smul_mem_fd τ
  set q : SL(2, ℤ) ⧸ Γ := QuotientGroup.mk h
  have hq : (Quotient.out q)⁻¹ * h ∈ Γ :=
    (QuotientGroup.eq (a := Quotient.out q) (b := h)).mp (QuotientGroup.out_eq' q)
  refine ⟨(Quotient.out q)⁻¹ * h, hq, Set.mem_iUnion.2 ⟨q, ?_⟩⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, ← mul_smul, mul_inv_cancel_left]
  exact hh

theorem aedisjoint_smul_gammaFundamentalSet {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : (-1 : SL(2, ℤ)) ∈ Γ) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (hne : ∃ τ : ℍ, γ • τ ≠ τ) :
    AEDisjoint volume (γ • gammaFundamentalSet Γ) (gammaFundamentalSet Γ) := by
  have : Fintype (SL(2, ℤ) ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  unfold gammaFundamentalSet
  rw [Set.smul_set_iUnion, AEDisjoint.iUnion_left_iff]
  intro q
  rw [AEDisjoint.iUnion_right_iff]
  intro q'
  set a := (Quotient.out q : SL(2, ℤ))
  set b := (Quotient.out q' : SL(2, ℤ))
  have key : ∀ ε : SL(2, ℤ), ε ∈ Γ → (∀ g : SL(2, ℤ), ε * g = g * ε) → (∀ τ : ℍ, ε • τ = τ) →
      b * γ * a⁻¹ ≠ ε := by
    intro ε hε hc hτ h
    have hc' : ∀ g : SL(2, ℤ), ε⁻¹ * g = g * ε⁻¹ := fun g => by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← hc g, inv_mul_cancel_left]
    have ha : a = ε⁻¹ * b * γ := by rw [← h]; group
    have hqq : q' = q := by
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
      change (QuotientGroup.mk b : SL(2, ℤ) ⧸ Γ) = QuotientGroup.mk a
      rw [QuotientGroup.eq, ha, show b⁻¹ * (ε⁻¹ * b * γ) = ε⁻¹ * γ by
        rw [← mul_assoc, ← mul_assoc, ← hc' b⁻¹]; group]
      exact Γ.mul_mem (Γ.inv_mem hε) hγ
    have hb : b = a := by simp only [b, a, hqq]
    have hγε : γ = ε := by
      rw [hb] at h
      calc γ = a⁻¹ * (a * γ * a⁻¹) * a := by group
        _ = a⁻¹ * ε * a := by rw [h]
        _ = ε := by rw [mul_assoc, hc a, inv_mul_cancel_left]
    obtain ⟨τ, hτ'⟩ := hne
    exact hτ' (by rw [hγε, hτ])
  have h1 : b * γ * a⁻¹ ≠ 1 := key 1 Γ.one_mem (fun g => by simp) (fun τ => one_smul _ _)
  have h2 : b * γ * a⁻¹ ≠ -1 := key (-1) hΓ (fun g => by simp)
    (fun τ => by rw [ModularGroup.SL_neg_smul, one_smul])
  have hset : (γ • a⁻¹ • (𝒟 : Set ℍ)) ∩ b⁻¹ • (𝒟 : Set ℍ) =
      b⁻¹ • ((b * γ * a⁻¹) • (𝒟 : Set ℍ) ∩ 𝒟) := by
    rw [Set.smul_set_inter, ← mul_smul, ← mul_smul,
      show b⁻¹ * (b * γ * a⁻¹) = γ * a⁻¹ by group]
  rw [AEDisjoint, hset, measure_smul]
  exact ModularGroup.aedisjoint_smul_fd h1 h2

theorem isFundamentalDomain_gammaFundamentalSet {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : (-1 : SL(2, ℤ)) ∈ Γ) : IsFundamentalDomain (Eff Γ) (gammaFundamentalSet Γ) :=
  isFundamentalDomain_eff (measurableSet_gammaFundamentalSet Γ).nullMeasurableSet
    (exists_smul_mem_gammaFundamentalSet Γ) fun _ hγ hne =>
      aedisjoint_smul_gammaFundamentalSet hΓ hγ hne

theorem smul_eq_mapGL_smul (g : SL(2, ℤ)) (τ : ℍ) :
    g • τ = (Matrix.SpecialLinearGroup.mapGL ℝ g) • τ :=
  MulAction.compHom_smul_def (Matrix.SpecialLinearGroup.mapGL ℝ) g τ

end GammaFundamentalSet

open GammaFundamentalSet in
-- **Moving an integral between fundamental sets of conjugate subgroups.** For finite-index
-- subgroups `Γ₁, Γ₂` of `SL(2, ℤ)` containing `-1`, and `α ∈ GL(2, ℝ)` conjugating `Γ₂` onto `Γ₁`,
-- the integral of a `Γ₁`-invariant function over the fundamental set of `Γ₁` equals the integral of
-- `φ (α • ·)` over the fundamental set of `Γ₂`.
theorem setIntegral_gammaFundamentalSet_comp_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} [Γ₁.FiniteIndex] [Γ₂.FiniteIndex]
    (h₁ : (-1 : SL(2, ℤ)) ∈ Γ₁) (h₂ : (-1 : SL(2, ℤ)) ∈ Γ₂) (α : GL (Fin 2) ℝ)
    (hα : ∀ γ ∈ Γ₂, ∃ δ ∈ Γ₁,
      α * Matrix.SpecialLinearGroup.mapGL ℝ γ = Matrix.SpecialLinearGroup.mapGL ℝ δ * α)
    (hα' : ∀ δ ∈ Γ₁, ∃ γ ∈ Γ₂,
      α * Matrix.SpecialLinearGroup.mapGL ℝ γ = Matrix.SpecialLinearGroup.mapGL ℝ δ * α)
    {φ : ℍ → E} (hφ : ∀ δ ∈ Γ₁, ∀ τ, φ (δ • τ) = φ τ) :
    ∫ τ in gammaFundamentalSet Γ₁, φ τ = ∫ τ in gammaFundamentalSet Γ₂, φ (α • τ) := by
  have hconj : ∀ γ δ : SL(2, ℤ),
      α * Matrix.SpecialLinearGroup.mapGL ℝ γ = Matrix.SpecialLinearGroup.mapGL ℝ δ * α →
      ∀ x : ℍ, δ • (α • x) = α • (γ • x) := by
    intro γ δ h x
    rw [smul_eq_mapGL_smul, smul_eq_mapGL_smul, ← mul_smul, ← mul_smul, h]
  set S := (fun x : ℍ => α • x) '' gammaFundamentalSet Γ₂
  have hemb := (Homeomorph.smul α (α := ℍ)).measurableEmbedding
  have hS : IsFundamentalDomain (Eff Γ₁) S := by
    refine isFundamentalDomain_eff
      (hemb.measurableSet_image.mpr (measurableSet_gammaFundamentalSet Γ₂)).nullMeasurableSet
      (fun τ => ?_) (fun δ hδ hne => ?_)
    · obtain ⟨γ, hγ, hmem⟩ := exists_smul_mem_gammaFundamentalSet Γ₂ (α⁻¹ • τ)
      obtain ⟨δ, hδ, h⟩ := hα γ hγ
      refine ⟨δ, hδ, ⟨γ • α⁻¹ • τ, hmem, ?_⟩⟩
      change α • γ • α⁻¹ • τ = δ • τ
      rw [← hconj γ δ h, smul_inv_smul]
    · obtain ⟨γ, hγ, h⟩ := hα' δ hδ
      have hγne : ∃ τ : ℍ, γ • τ ≠ τ := by
        obtain ⟨τ, hτ⟩ := hne
        refine ⟨α⁻¹ • τ, fun hfix => hτ ?_⟩
        rw [← smul_inv_smul α τ, hconj γ δ h, hfix]
      have hset : δ • S = (fun x : ℍ => α • x) '' (γ • gammaFundamentalSet Γ₂) := by
        rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
        exact Set.image_congr fun x _ => hconj γ δ h x
      rw [hset, AEDisjoint, ← Set.image_inter (MulAction.injective α), Set.image_smul,
        measure_smul]
      exact aedisjoint_smul_gammaFundamentalSet h₂ hγ hγne
  rw [(isFundamentalDomain_gammaFundamentalSet h₁).setIntegral_eq hS (f := φ) (fun q τ => by
    induction q using QuotientGroup.induction_on with
    | H δ => exact hφ δ δ.2 τ)]
  exact (measurePreserving_smul α volume).setIntegral_image_emb hemb φ _
