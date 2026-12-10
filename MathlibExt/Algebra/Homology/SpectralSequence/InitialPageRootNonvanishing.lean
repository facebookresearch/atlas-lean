/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageTower
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.Grp.AB

/-!
# Nonzero roots in the actual native initial-page infinity quotient

If all incoming page maps vanish, the original recursive boundary kernels
stay equal to their first zero kernel. A nonzero starting-page root that
lifts to every actual finite cycle stage therefore survives in the native
intersection/union quotient. The image of its native `ULift ℤ` map lies in
every stage subobject. No compatible infinite cohomology lift or supplied
infinity-page comparison is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u w

namespace CategoryTheory.SpectralSequence

variable {I : Type w} {c : ℤ → ComplexShape I} {r₀ : ℤ}
  (S : SpectralSequence Ab.{u} c r₀) (i : I)

/-- Zero actual incoming maps keep the native infinite boundary object
zero, by the original recursive boundary-kernel comparisons. -/
theorem initialPageBoundariesInfinity_isZero_of_incoming_zero
    (hin : ∀ k : ℕ, ((S.page (r₀ + (k : ℤ)) (by omega)).sc i).f = 0) :
    IsZero ((initialPageBoundariesInfinity S i : Subobject
      ((S.page (r₀ + (0 : ℕ)) (by omega)).X i)) : Ab.{u}) := by
  let X := (S.page (r₀ + (0 : ℕ)) (by omega)).X i
  let f : kernel (𝟙 X) ⟶ X := kernel.ι (𝟙 X) ≫ 𝟙 X
  have hzero : IsZero ((initialPageBoundarySubobject S i 0 : Subobject X) : Ab.{u}) := by
    change IsZero ((Subobject.mk f : Subobject X) : Ab.{u})
    exact (isZero_kernel_of_mono (𝟙 X)).of_iso (Subobject.underlyingIso f)
  have heq (k : ℕ) : initialPageBoundarySubobject S i k = initialPageBoundarySubobject S i 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← initialPageBoundarySubobject_succ_eq_of_incoming_zero S i k (hin k)]
      exact ih
  have h∞ : initialPageBoundariesInfinity S i = initialPageBoundarySubobject S i 0 := by
    dsimp only [initialPageBoundariesInfinity]
    simp only [heq, iSup_const]
  rw [h∞]
  exact hzero

/-- A common nonzero starting-page root in all actual finite cycle
stages survives in the genuine native infinity quotient whenever the
actual incoming maps vanish. This uses the original stage inclusions
and cokernel, with no weak-convergence or limiting-lift premise. -/
theorem initialPageInfinity_not_isZero_of_common_stage_root
    (x : (S.page (r₀ + (0 : ℕ)) (by omega)).X i) (hx : x ≠ 0)
    (hlift : ∀ k : ℕ, ∃ z : (initialPageStage S i k).obj,
      (initialPageStage S i k).incl z = x)
    (hin : ∀ k : ℕ, ((S.page (r₀ + (k : ℤ)) (by omega)).sc i).f = 0) :
    ¬ IsZero (initialPageInfinity S i) := by
  intro h∞
  let X := (S.page (r₀ + (0 : ℕ)) (by omega)).X i
  let f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ X :=
    AddCommGrpCat.ofHom (uliftZMultiplesHom X x)
  let R : Subobject X := Subobject.mk (image.ι f)
  let Z := initialPageCyclesInfinity S i
  let B := initialPageBoundariesInfinity S i
  have hRstage (k : ℕ) : R ≤ initialPageCycleSubobject S i k := by
    obtain ⟨z, hz⟩ := hlift k
    let g : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ (initialPageStage S i k).obj :=
      AddCommGrpCat.ofHom (uliftZMultiplesHom (initialPageStage S i k).obj z)
    have hg : g ≫ (initialPageStage S i k).incl = f := by
      ext t
      change ((initialPageStage S i k).incl).hom (t.down • z) = t.down • x
      rw [map_zsmul, hz]
    letI := (initialPageStage S i k).mono_incl
    let F : MonoFactorisation f :=
      { I := (initialPageStage S i k).obj
        m := (initialPageStage S i k).incl
        e := g
        fac := hg }
    exact Subobject.mk_le_mk_of_comm (image.lift F) (image.lift_fac F)
  have hRZ : R ≤ Z := by
    change R ≤ ⨅ k : ℕ, initialPageCycleSubobject S i k
    exact le_iInf hRstage
  have hB : IsZero (B : Ab.{u}) := initialPageBoundariesInfinity_isZero_of_incoming_zero S i hin
  let a := Subobject.ofLE B Z (initialPageBoundariesInfinity_le_cycles S i)
  have hc : IsZero (cokernel a) := h∞
  have ha : Epi a := by
    apply Preadditive.epi_of_cancel_zero
    intro T g hg
    let v := cokernel.desc a g hg
    have hv : v = 0 := hc.eq_of_src _ _
    have h := cokernel.π_desc a g hg
    rw [hv, comp_zero] at h
    exact h.symm
  letI := ha
  have hZ : IsZero (Z : Ab.{u}) := IsZero.of_epi a hB
  have hR : IsZero (R : Ab.{u}) := IsZero.of_mono (Subobject.ofLE R Z hRZ) hZ
  have hImage : IsZero (image f) := hR.of_iso (Subobject.underlyingIso (image.ι f)).symm
  have hfac : factorThruImage f = 0 := hImage.eq_of_tgt _ _
  have hf : f = 0 := by rw [← image.fac, hfac, zero_comp]
  have h := ConcreteCategory.congr_hom hf ⟨(1 : ℤ)⟩
  change (1 : ℤ) • x = 0 at h
  exact hx (by simpa only [one_zsmul] using h)

end CategoryTheory.SpectralSequence
