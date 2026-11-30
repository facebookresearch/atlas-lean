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
public import MathlibExt.RingTheory.DiscreteValuationRing.FiniteResidueFieldExtension
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Lifting common eigenvalues on λ-integral forms into `ℂ`

`MetaMathlibExt.DeligneSerre67.exists_eigenform_lift_of_family`: for a commuting family of
endomorphisms of the λ-integral forms of type `(k, ε)` with a common eigenvector modulo `𝔪`, main's
`IsDiscreteValuationRing.exists_eigenvector_baseChange_residue_eq` (Deligne–Serre's Lemme 6.11),
an embedding into `ℂ` of the extension it produces, and a normalization give a form of type
`(k, ε)` with coefficients in a discrete valuation ring `O' ⊆ ℂ` over `O`, not `≡ 0` modulo `𝔪'`,
that is a common eigenvector with eigenvalues in `O'` lifting the given ones; the residue field of
`O'` is finite when that of `O` is. Also `heckeT_sub_smul_mem`: the congruences of a datum of
Théorème 6.7.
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

-- Main's Lemme 6.11 on the λ-integral forms of type `(k, ε)`, carried into `ℂ` and normalized: for
-- a commuting family `𝒯` of endomorphisms, restrictions of the `ℂ`-linear `Tc L`, with a common
-- eigenvector `f₀` modulo `𝔪` and eigenvalues `c L`, a form `g` of type `(k, ε)` with coefficients
-- in a discrete valuation ring `O' ⊆ ℂ` over `O`, not `≡ 0`, is an eigenvector of every `Tc L` with
-- an eigenvalue in `O'` congruent to `c L`. Helper for Deligne–Serre's §6.10.
theorem exists_eigenform_lift_of_family
    (𝒯 : Set (Module.End O (lambdaIntegral O N (k : ℤ) ε)))
    (h𝒯 : ∀ S ∈ 𝒯, ∀ L ∈ 𝒯, Commute S L)
    (Tc : Module.End O (lambdaIntegral O N (k : ℤ) ε) →
      ModularForm (Gamma1 N) (k : ℤ) →ₗ[ℂ] ModularForm (Gamma1 N) (k : ℤ))
    (hTc : ∀ L ∈ 𝒯, ∀ m, (L m : ModularForm (Gamma1 N) (k : ℤ)) = Tc L m)
    (f₀ : lambdaIntegral O N (k : ℤ) ε)
    (hf₀ : f₀ ∉ IsLocalRing.maximalIdeal O • (⊤ : Submodule O (lambdaIntegral O N (k : ℤ) ε)))
    (c : Module.End O (lambdaIntegral O N (k : ℤ) ε) → O)
    (hc : ∀ L ∈ 𝒯, L f₀ - c L • f₀ ∈
      IsLocalRing.maximalIdeal O • (⊤ : Submodule O (lambdaIntegral O N (k : ℤ) ε))) :
    ∃ (O' : Subring ℂ) (_ : IsDiscreteValuationRing O') (hO : O ≤ O'),
      (IsLocalRing.maximalIdeal O').comap (Subring.inclusion hO) = IsLocalRing.maximalIdeal O ∧
      (Finite (IsLocalRing.ResidueField O) → Finite (IsLocalRing.ResidueField O')) ∧
      ∃ g : ModularForm (Gamma1 N) (k : ℤ), ModularForm.HasNebentypus ε g ∧
        (∀ n, qCoeff g n ∈ O') ∧ (∃ n, ¬InMax O' (qCoeff g n)) ∧
        ∀ L ∈ 𝒯, ∃ a' : O', Tc L g = (a' : ℂ) • g ∧
          a' - Subring.inclusion hO (c L) ∈ IsLocalRing.maximalIdeal O' := by
  classical
  have := finite_lambdaIntegral (O := O) (N := N) (k := (k : ℤ)) (ε := ε)
  have := free_lambdaIntegral (O := O) (N := N) (k := (k : ℤ)) (ε := ε)
  -- Deligne–Serre's Lemme 6.11
  obtain ⟨K', _, _, _, _, O'', _, _, _, hfin, -, hcomap, f', hf'0, heig⟩ :=
    IsDiscreteValuationRing.exists_eigenvector_baseChange_residue_eq (FractionRing O) 𝒯 h𝒯 f₀
      hf₀ c hc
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
  have hfinite : Finite (IsLocalRing.ResidueField O) →
      Finite (IsLocalRing.ResidueField ψ.range) := fun _ => by
    have := IsDiscreteValuationRing.finite_residueField_of_finiteDimensional (FractionRing O)
      (K' := K') (O' := O'') O''.subtype_injective hcomap
    exact Finite.of_equiv _ (IsLocalRing.ResidueField.mapEquiv e).toEquiv
  -- the form attached to `f'`, normalized
  set g := tensorToForm O N (k : ℤ) ε ψ hψ f' with hg
  have hg0 : g ≠ 0 := fun h =>
    hf'0 (tensorToForm_injective ψ hψ hψinj (h.trans (map_zero _).symm))
  obtain ⟨s, -, hsR, hsnz⟩ :=
    exists_smul_not_inMax (R := ψ.range) hg0 fun n => qCoeff_tensorToForm_mem ψ hψ f' n
  have htype : ModularForm.HasNebentypus ε (s • g) := by
    rw [← ModularForm.mem_typeSubmodule]
    exact Submodule.smul_mem _ _
      (ModularForm.mem_typeSubmodule.mpr (tensorToForm_hasNebentypus ψ hψ f'))
  refine ⟨ψ.range, inferInstance, hO, hcomapO, hfinite, s • g, htype, hsR, hsnz,
    fun L hL => ?_⟩
  obtain ⟨a', ha'1, ha'2⟩ := heig L hL
  have hTg : Tc L g = ψ a' • g := by
    rw [hg, ← tensorToForm_baseChange ψ hψ L (Tc L) (hTc L hL) f', ha'1, tensorToForm_smul]
  refine ⟨e a', ?_, ?_⟩
  · rw [map_smul, hTg, smul_comm]
    rfl
  · have h3 := (hm _).mpr ha'2
    rw [map_sub, he] at h3
    rw [← neg_sub]
    exact neg_mem h3

end MetaMathlibExt.DeligneSerre67
