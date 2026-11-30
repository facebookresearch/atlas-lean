/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EigenformTransport
public import MathlibExt.NumberTheory.ModularForms.LambdaIntegralHecke
public import MathlibExt.RingTheory.DiscreteValuationRing.LiftEigenvalues
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Lifting eigenforms modulo `λ` away from `Nℓ`

`MetaMathlibExt.DeligneSerre67.exists_eigenform_lift_of_isDatum`: a datum of Deligne–Serre's
Théorème 6.7, an eigenform modulo `λ` of the `T_p`, `p ∤ Nℓ`, lifts to a form of type `(k, ε)`
with coefficients in a discrete valuation ring `O' ⊆ ℂ` over `O`, not `≡ 0` modulo `𝔪'`, that is
an eigenform of the `T_p`, `p ∤ Nℓ`, with eigenvalues lifting the `a_p`. This applies main's
`IsDiscreteValuationRing.exists_eigenvector_baseChange_residue_eq` (Lemme 6.11) to the
λ-integral forms and embeds the extension it produces into `ℂ`.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass

namespace MetaMathlibExt.DeligneSerre67

open CongruentForms

variable {O : Subring ℂ} [IsDiscreteValuationRing O] {N ℓ k : ℕ} [NeZero N]
  {ε : DirichletCharacter ℂ N}

omit [IsDiscreteValuationRing O] [NeZero N] in
-- A prime `p ∤ Nℓ` does not divide `N`.
theorem not_dvd_left_of_not_dvd_mul {p : ℕ} (h : ¬p ∣ N * ℓ) : ¬p ∣ N :=
  fun h' => h (dvd_mul_of_dvd_left h' ℓ)

omit [NeZero N] in
-- The datum's congruence `T_p f ≡ a_p f` modulo `𝔪`, for any representative of `a_p`.
theorem heckeT_sub_smul_mem {T : ℕ → ModularForm (Gamma1 N) (k : ℤ) →ₗ[ℂ]
      ModularForm (Gamma1 N) (k : ℤ)} (hT : IsHeckeFamily ε T)
    {f : ModularForm (Gamma1 N) (k : ℤ)} {a : ℕ → IsLocalRing.ResidueField O}
    (hf : IsDatum O N ℓ k ε f a) (hfM : f ∈ lambdaIntegral O N (k : ℤ) ε) {p : ℕ} (hp : p.Prime)
    (hpN : ¬p ∣ N * ℓ) {c : O} (hc : IsLocalRing.residue O c = a p) :
    lambdaIntegralHeckeT hf.2.1 hT hp (not_dvd_left_of_not_dvd_mul hpN) ⟨f, hfM⟩ - c • ⟨f, hfM⟩ ∈
      IsLocalRing.maximalIdeal O • (⊤ : Submodule O (lambdaIntegral O N (k : ℤ) ε)) := by
  rw [mem_maximalIdeal_smul_top_iff]
  intro n
  obtain ⟨y, z, hy, hz, hyz⟩ := hf.2.2.2.2.2 p hp hpN n
  have hTf := (hT p hp (not_dvd_left_of_not_dvd_mul hpN) f hf.2.2.1).2 n
  refine ⟨y - c * z, ?_, ?_⟩
  · rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_mul, hyz, hc, sub_self]
  · rw [Submodule.coe_sub, Submodule.coe_smul, qCoeff_sub]
    change _ = qCoeff (T p f) n - qCoeff ⇑((c : ℂ) • f) n
    rw [qCoeff_smul, hTf, ← hy, ← hz]
    push_cast
    ring

-- Lifting an eigenform modulo `λ` to an eigenform of the `T_p`, `p ∤ Nℓ` (Deligne–Serre §6.10,
-- away from `ℓ`): main's Lemme 6.11 on the λ-integral forms, carried into `ℂ` and normalized.
theorem exists_eigenform_lift_of_isDatum
    (T : ℕ → ModularForm (Gamma1 N) (k : ℤ) →ₗ[ℂ] ModularForm (Gamma1 N) (k : ℤ))
    (hT : IsHeckeFamily ε T) {f : ModularForm (Gamma1 N) (k : ℤ)}
    {a : ℕ → IsLocalRing.ResidueField O} (hf : IsDatum O N ℓ k ε f a) :
    ∃ (O' : Subring ℂ) (_ : IsDiscreteValuationRing O') (hO : O ≤ O'),
      (IsLocalRing.maximalIdeal O').comap (Subring.inclusion hO) = IsLocalRing.maximalIdeal O ∧
      ∃ f' : ModularForm (Gamma1 N) (k : ℤ), ModularForm.HasNebentypus ε f' ∧
        (∀ n, qCoeff f' n ∈ O') ∧ (∃ n, ¬InMax O' (qCoeff f' n)) ∧
        ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ → ∃ a' : O',
          (∀ n, heckeCoeff N ε f' p n = a' * qCoeff f' n) ∧
          ∃ y : O, IsLocalRing.residue O y = a p ∧
            a' - Subring.inclusion hO y ∈ IsLocalRing.maximalIdeal O' := by
  classical
  have := finite_lambdaIntegral (O := O) (N := N) (k := (k : ℤ)) (ε := ε)
  have := free_lambdaIntegral (O := O) (N := N) (k := (k : ℤ)) (ε := ε)
  have hfM : f ∈ lambdaIntegral O N (k : ℤ) ε := mem_lambdaIntegral.mpr ⟨hf.2.2.1, hf.2.2.2.1⟩
  let f₀ : lambdaIntegral O N (k : ℤ) ε := ⟨f, hfM⟩
  have hf₀ : f₀ ∉
      IsLocalRing.maximalIdeal O • (⊤ : Submodule O (lambdaIntegral O N (k : ℤ) ε)) := by
    intro h
    obtain ⟨n, hn⟩ := hf.2.2.2.2.1
    exact hn ((mem_maximalIdeal_smul_top_iff f₀).mp h n)
  -- the Hecke operators `T_p`, `p ∤ Nℓ`, on the λ-integral forms
  let Tp : ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ → Module.End O (lambdaIntegral O N (k : ℤ) ε) :=
    fun p hp hpN => lambdaIntegralHeckeT hf.2.1 hT hp (not_dvd_left_of_not_dvd_mul hpN)
  let 𝒯 : Set (Module.End O (lambdaIntegral O N (k : ℤ) ε)) :=
    {L | ∃ p, ∃ hp : p.Prime, ∃ hpN : ¬p ∣ N * ℓ, L = Tp p hp hpN}
  have h𝒯 : ∀ S ∈ 𝒯, ∀ L ∈ 𝒯, Commute S L := by
    rintro _ ⟨p, hp, hpN, rfl⟩ _ ⟨q, hq, hqN, rfl⟩
    exact commute_lambdaIntegralHeckeT _ _ _ _ _ _
  let rep : IsLocalRing.ResidueField O → O := fun x => (IsLocalRing.residue_surjective x).choose
  have hrep : ∀ x, IsLocalRing.residue O (rep x) = x := fun x =>
    (IsLocalRing.residue_surjective x).choose_spec
  let aO : Module.End O (lambdaIntegral O N (k : ℤ) ε) → O := fun L =>
    if h : ∃ p, ∃ hp : p.Prime, ∃ hpN : ¬p ∣ N * ℓ, L = Tp p hp hpN then rep (a h.choose) else 0
  have ha : ∀ L ∈ 𝒯, L f₀ - aO L • f₀ ∈
      IsLocalRing.maximalIdeal O • (⊤ : Submodule O (lambdaIntegral O N (k : ℤ) ε)) := by
    intro L hL
    rw [show aO L = rep (a hL.choose) from dite_eq_left_of_eq_true (eq_true hL)]
    obtain ⟨hp, hpN, hL'⟩ := hL.choose_spec
    rw [show L f₀ = Tp _ hp hpN f₀ from congrArg (fun F => F f₀) hL']
    exact heckeT_sub_smul_mem hT hf hfM hp hpN (hrep _)
  -- Deligne–Serre's Lemme 6.11
  obtain ⟨K', _, _, _, _, O'', _, _, _, hfin, -, hcomap, f', hf'0, heig⟩ :=
    IsDiscreteValuationRing.exists_eigenvector_baseChange_residue_eq (FractionRing O) 𝒯 h𝒯 f₀
      hf₀ aO ha
  -- an embedding of `K'` into `ℂ` over `O`
  have hinjK : Function.Injective (algebraMap O K') := by
    rw [IsScalarTower.algebraMap_eq O (FractionRing O) K']
    exact (algebraMap (FractionRing O) K').injective.comp (IsFractionRing.injective O _)
  have : Module.IsTorsionFree O K' := Module.isTorsionFree_iff_algebraMap_injective.mpr hinjK
  have : Algebra.IsAlgebraic O (FractionRing O) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors O)
  have : Algebra.IsAlgebraic (FractionRing O) K' := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic O K' := Algebra.IsAlgebraic.trans O (FractionRing O) K'
  let φ : K' →ₐ[O] ℂ := IsAlgClosed.lift
  let ψ : O'' →+* ℂ := φ.toRingHom.comp O''.subtype
  have hψinj : Function.Injective ψ := φ.toRingHom.injective.comp O''.subtype_injective
  have hψ : ∀ o : O, ψ (algebraMap O O'' o) = o := by
    intro o
    change φ (algebraMap O'' K' (algebraMap O O'' o)) = o
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    rfl
  -- the image `O'` of `O''` in `ℂ`
  let e : O'' ≃+* ψ.range := RingEquiv.ofBijective ψ.rangeRestrict
    ⟨fun x y h => hψinj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
  have : IsDiscreteValuationRing ψ.range :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  have hO : O ≤ ψ.range := fun o ho => ⟨algebraMap O O'' ⟨o, ho⟩, hψ _⟩
  have he : ∀ o : O, e (algebraMap O O'' o) = Subring.inclusion hO o := fun o =>
    Subtype.ext (hψ o)
  have hm : ∀ x : O'', e x ∈ IsLocalRing.maximalIdeal ψ.range ↔
      x ∈ IsLocalRing.maximalIdeal O'' := by
    intro x
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MulEquiv.isUnit_map]
  have hcomapO : (IsLocalRing.maximalIdeal ψ.range).comap (Subring.inclusion hO) =
      IsLocalRing.maximalIdeal O := by
    ext o
    rw [Ideal.mem_comap, ← he, hm, ← Ideal.mem_comap, hcomap]
  -- the form attached to `f'`, normalized
  set g := tensorToForm O N (k : ℤ) ε ψ hψ f' with hg
  have hg0 : g ≠ 0 := fun h =>
    hf'0 (tensorToForm_injective ψ hψ hψinj (h.trans (map_zero _).symm))
  obtain ⟨c, -, hcR, hcnz⟩ :=
    exists_smul_not_inMax (R := ψ.range) hg0 fun n => qCoeff_tensorToForm_mem ψ hψ f' n
  have htype : ModularForm.HasNebentypus ε (c • g) := by
    rw [← ModularForm.mem_typeSubmodule]
    exact Submodule.smul_mem _ _
      (ModularForm.mem_typeSubmodule.mpr (tensorToForm_hasNebentypus ψ hψ f'))
  refine ⟨ψ.range, inferInstance, hO, hcomapO, c • g, htype, hcR, hcnz, fun p hp hpN => ?_⟩
  obtain ⟨a', ha'1, ha'2⟩ := heig (Tp p hp hpN) ⟨p, hp, hpN, rfl⟩
  have hTg : T p g = ψ a' • g := by
    rw [hg, ← tensorToForm_baseChange ψ hψ (Tp p hp hpN) (T p) (fun _ => rfl) f', ha'1,
      tensorToForm_smul]
  have hTcg : T p (c • g) = ψ a' • (c • g) := by rw [map_smul, hTg, smul_comm]
  refine ⟨e a', fun n => ?_, rep (a p), hrep _, ?_⟩
  · rw [← (hT p hp (not_dvd_left_of_not_dvd_mul hpN) (c • g) htype).2 n, hTcg, qCoeff_smul]
    rfl
  · have hL : Tp p hp hpN ∈ 𝒯 := ⟨p, hp, hpN, rfl⟩
    have hsub := LiftEigenvalues.sub_mem_of_eigen hf₀ (Tp p hp hpN)
      (heckeT_sub_smul_mem hT hf hfM hp hpN (hrep (a p))) (ha _ hL)
    have h1 : algebraMap O O'' (rep (a p) - aO (Tp p hp hpN)) ∈ IsLocalRing.maximalIdeal O'' := by
      rw [← Ideal.mem_comap, hcomap]
      exact hsub
    have h2 := add_mem h1 ha'2
    rw [map_sub, sub_add_sub_cancel] at h2
    have h3 := (hm _).mpr h2
    rw [map_sub, he] at h3
    rw [← neg_sub]
    exact neg_mem h3

end MetaMathlibExt.DeligneSerre67
