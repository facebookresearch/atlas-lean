/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RingTheory.LocalRing.MinimalFreeResolution
public import MathlibExt.Algebra.Category.ModuleCat.NativeTorProjectiveDimensionUniverse
public import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Finite modules detected by residue-field Tor

The local criterion uses original finite modules, minimal finite free covers,
the canonical native Tor boundary, the actual residue tensor, and Nakayama.
No projective-dimension bound on the finite module is an input.

The finite residue-field dimension application follows by native Tor
dimension shifting and the bound on the other original coefficient.
-/

@[expose] public section

noncomputable section

open Function IsLocalRing CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.UniverseTensor
open ModuleCat.UniverseTensor

universe u v

namespace ModuleCat

/-- Vanishing of residue-field Tor in degree one forces a finite module over
a Noetherian local ring to be projective. -/
theorem projective_of_isZero_residueField_Tor_one
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hTor : IsZero (((Tor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R (ResidueField R))).obj M)) :
    Projective M := by
  let k := ResidueField R
  let K := ModuleCat.of R k
  obtain ⟨P, _, _, _, _, f, hsurj, hminimal⟩ :=
    Module.exists_minimal_finite_presentation R M
  let S := f.shortComplexKer
  have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hsurj
  have hP : Projective S.X₂ := inferInstance
  have hTensor : (LinearMap.ker f).subtype.lTensor k = 0 := by
    ext q y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    apply (TensorProduct.quotTensorEquivQuotSMul P (maximalIdeal R)).injective
    change Submodule.Quotient.mk (r • (y : P)) = 0
    exact (Submodule.Quotient.mk_eq_zero
      (maximalIdeal R • (⊤ : Submodule R P))).mpr
        ((maximalIdeal R • (⊤ : Submodule R P)).smul_mem r (hminimal y.property))
  have hTensorMap : ModuleCat.ofHom (S.f.hom.lTensor k) = 0 :=
    congrArg ModuleCat.ofHom hTensor
  let eP := nativeTorZeroIso.{u, 0} R K S.X₂
  let eKer := nativeTorZeroIso.{u, 0} R K S.X₁
  have hTorMap : ((Tor (ModuleCat.{u} R) 0).obj K).map S.f = 0 := by
    have hnat := nativeTorZeroIso_hom_naturality_resolved.{u, 0} R K S.f
    have hright : eKer.hom ≫ ModuleCat.ofHom (S.f.hom.lTensor k) = 0 :=
      hTensorMap ▸ comp_zero
    exact (cancel_mono eP.hom).mp (hnat.trans hright |>.trans zero_comp.symm)
  let δ := nativeTorConnecting.{u, 0} R K S hS 0
  let _ : IsIso δ :=
    nativeTorConnecting_isIso.{u, 0} R K S hS 0
      (isZero_Tor_succ_of_projective (ModuleCat.{u} R) K S.X₂ 0) hTorMap
  have hKerTor : IsZero (((Tor (ModuleCat.{u} R) 0).obj K).obj S.X₁) :=
    hTor.of_iso (asIso δ).symm
  have hKerTensor : IsZero (ModuleCat.of R (k ⊗[R] S.X₁)) :=
    hKerTor.of_iso eKer.symm
  have hKerSub : Subsingleton (LinearMap.ker f) :=
    (IsLocalRing.subsingleton_tensorProduct (R := R) (M := LinearMap.ker f)).mp
      (ModuleCat.subsingleton_of_isZero hKerTensor)
  have hinj : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp hKerSub)
  let _ : IsIso (ModuleCat.ofHom f) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, hsurj⟩
  exact Projective.of_iso (asIso (ModuleCat.ofHom f)) (by infer_instance)

/-- A single vanishing residue-field Tor group detects the corresponding
projective-dimension bound on the original finite module. -/
theorem hasProjectiveDimensionLE_of_isZero_residueField_Tor
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (d : ℕ) (M : ModuleCat.{u} R) [Module.Finite R M]
    (hTor : IsZero (((Tor (ModuleCat.{u} R) (d + 1)).obj
      (ModuleCat.of R (ResidueField R))).obj M)) :
    HasProjectiveDimensionLE M d := by
  induction d generalizing M with
  | zero =>
      exact (projective_iff_hasProjectiveDimensionLE_zero M).mp
        (projective_of_isZero_residueField_Tor_one R M hTor)
  | succ d ih =>
      let K := ModuleCat.of R (ResidueField R)
      obtain ⟨P, _, _, _, _, f, hsurj⟩ := Module.exists_finite_presentation R M
      let S := f.shortComplexKer
      have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hsurj
      have hP : Projective S.X₂ := inferInstance
      have hTorP : IsZero (((Tor (ModuleCat.{u} R) (d + 1)).obj K).obj S.X₂) :=
        isZero_Tor_succ_of_projective (ModuleCat.{u} R) K S.X₂ d
      have hmap : ((Tor (ModuleCat.{u} R) (d + 1)).obj K).map S.f = 0 :=
        hTorP.eq_of_tgt _ _
      let δ := nativeTorConnecting.{u, 0} R K S hS (d + 1)
      let _ : IsIso δ :=
        nativeTorConnecting_isIso.{u, 0} R K S hS (d + 1)
          (isZero_Tor_succ_of_projective (ModuleCat.{u} R) K S.X₂ (d + 1)) hmap
      have hKerTor : IsZero (((Tor (ModuleCat.{u} R) (d + 1)).obj K).obj S.X₁) :=
        hTor.of_iso (asIso δ).symm
      let _ : HasProjectiveDimensionLE S.X₁ d := ih S.X₁ hKerTor
      exact (hS.hasProjectiveDimensionLT_X₃_iff d hP).mpr inferInstance

/-- An actual finite projective-dimension bound on the residue field bounds
every original finite module over the Noetherian local ring. -/
theorem hasProjectiveDimensionLE_of_residueField
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (d : ℕ)
    (hresidue : HasProjectiveDimensionLE (ModuleCat.of R (ResidueField R)) d)
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    HasProjectiveDimensionLE M d := by
  let K := ModuleCat.of R (ResidueField R)
  let _ : HasProjectiveDimensionLE K d := hresidue
  exact hasProjectiveDimensionLE_of_isZero_residueField_Tor R d M
    (nativeTor_isZero_of_projectiveDimensionLE_coefficient.{u, 0}
      R K M d (d + 1) (Nat.lt_succ_self d))

/-- The residue-field criterion retains an original finite module in an
independent universe whenever the ring is small in that module universe. -/
theorem hasProjectiveDimensionLE_of_residueField_of_small
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (d : ℕ)
    (hresidue : HasProjectiveDimensionLE (ModuleCat.of R (ResidueField R)) d)
    (M : ModuleCat.{v} R) [Module.Finite R M] [Small.{v} R] :
    HasProjectiveDimensionLE M d := by
  let N : ModuleCat.{u} R := ModuleCat.of R (Module.Finite.repr R M)
  let e : N ≃ₗ[R] M := Module.Finite.reprEquiv R M
  let _ : Module.Finite R N := Module.Finite.equiv e.symm
  let _ : HasProjectiveDimensionLE N d :=
    hasProjectiveDimensionLE_of_residueField R d hresidue N
  exact hasProjectiveDimensionLE_of_linearEquiv (M := N) (N := M) e d

end ModuleCat
