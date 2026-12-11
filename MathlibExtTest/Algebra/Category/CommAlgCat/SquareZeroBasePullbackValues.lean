/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PullbackRing
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Pullback
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PullbackNaturality
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PullbackBaer
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Scalar
public import MathlibExtTest.Algebra.Category.CommAlgCat.SquareZeroZModFourBaerGroup
public import MathlibExtTest.Algebra.Category.CommAlgCat.SquareZeroZModNineBaerInverse
public import Mathlib.Algebra.Algebra.Prod

/-!
# Base pullback values for nonsplit finite extensions

The first projection from (ℤ/3)² to ℤ/3 pulls back the ℤ/9 → ℤ/3 extension.
Its base can have unequal coordinates, while the original nonzero kernel
element retains frame one. The nonsurjective diagonal followed by that
projection is identity; the composition comparison recovers the original
extension after the coefficient restriction isomorphisms. The restricted
coefficient action distinguishes the two base coordinates on this nonzero class.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CommAlgCat CommAlgCat.FramedSquareZeroExtension

namespace MathlibExtTest.SquareZeroBasePullbackValues

abbrev S : CommAlgCat ℤ := CommAlgCat.of ℤ (ZMod 3)
abbrev T : CommAlgCat ℤ := CommAlgCat.of ℤ (ZMod 3 × ZMod 3)
abbrev M : ModuleCat (ZMod 3) := ModuleCat.of (ZMod 3) (ZMod 3)

abbrev first : T ⟶ S := CommAlgCat.ofHom (AlgHom.fst ℤ (ZMod 3) (ZMod 3))
abbrev diagonal : S ⟶ T :=
  CommAlgCat.ofHom ((AlgHom.id ℤ (ZMod 3)).prod (AlgHom.id ℤ (ZMod 3)))

/-- The diagonal misses the base coordinate pair (0,1). -/
theorem diagonal_not_surjective : ¬ Function.Surjective diagonal.hom := by
  intro h
  obtain ⟨x, hx⟩ := h ((0, 1) : ↥T)
  have hx0 : x = 0 := congrArg Prod.fst hx
  have hx1 : x = 1 := congrArg Prod.snd hx
  exact (by decide : (0 : ZMod 3) ≠ 1) (hx0.symm.trans hx1)

/-- The diagonal followed by the first projection is the identity on the original base. -/
theorem diagonal_first : diagonal ≫ first = 𝟙 S := by
  ext x
  rfl

/-- The framed extension representing the nonsplit inverse witness. -/
def representativeOfWitness {e : FramedSquareZeroExtension S M}
    (_ : ¬ e.neg.Equiv e) : FramedSquareZeroExtension S M := e

abbrev e : FramedSquareZeroExtension S M :=
  representativeOfWitness SquareZeroZModNineBaerInverse.no_neg_framed_equiv

abbrev c : Exalcomm S M := Quotient.mk' e
abbrev Mfirst : ModuleCat ↥T :=
  (ModuleCat.restrictScalars first.hom.toRingHom).obj M
abbrev Msecond : ModuleCat ↥S :=
  (ModuleCat.restrictScalars diagonal.hom.toRingHom).obj Mfirst
abbrev Mdirect : ModuleCat ↥S :=
  (ModuleCat.restrictScalars (diagonal ≫ first).hom.toRingHom).obj M
abbrev compositionCoefficient : Msecond.carrier →ₗ[↥S] Mdirect.carrier :=
  (basePullbackCompositionCoefficient M first diagonal).inv.hom
abbrev returnCoefficient : Mdirect.carrier →ₗ[↥S] M.carrier :=
  (ModuleCat.restrictScalarsId'App (diagonal ≫ first).hom.toRingHom
    (by ext x; rfl) M).hom.hom
abbrev P := e.basePullback first
abbrev Q := P.basePullback diagonal
abbrev firstClass : Exalcomm T Mfirst := Quotient.mk' P

private def three : ↥e.ker := ⟨(3 : ZMod 9), by
  change (ZMod.castHom (show 3 ∣ 9 by decide) (ZMod 3)) (3 : ZMod 9) = 0
  decide⟩

def offDiagonalLift : ↥(e.basePullbackRing first) :=
  e.basePullbackMk first (1 : ZMod 9) ((1, 2) : ↥T) (by decide)

/-- The compatible pair has unequal nonzero base coordinates and original lift one. -/
theorem off_diagonal_lift_values :
    (e.basePullbackProj first).hom offDiagonalLift = ((1, 2) : ↥T) ∧
      (e.basePullbackFst first).hom offDiagonalLift = (1 : ZMod 9) ∧
      ((e.basePullbackProj first).hom offDiagonalLift).1 ≠
        ((e.basePullbackProj first).hom offDiagonalLift).2 := by
  refine ⟨rfl, rfl, ?_⟩
  exact (by decide : (1 : ZMod 3) ≠ 2)

def firstKernel : ↥(RingHom.ker (e.basePullbackProj first).hom.toRingHom) :=
  ⟨e.basePullbackMk first (3 : ZMod 9) (0 : ↥T) (by decide), by
    change (e.basePullbackProj first).hom
      (e.basePullbackMk first (3 : ZMod 9) (0 : ↥T) _) = 0
    rfl⟩

private theorem three_ne_zero_of_map {A : CommAlgCat ℤ} (f : A ⟶ e.E) :
    (3 : ↥A) ≠ 0 := by
  intro h
  have hm := congrArg (fun x : ↥A => f.hom x) h
  have hnat : f.hom (3 : ↥A) = (3 : ↥e.E) := _root_.map_natCast f.hom 3
  have hzero : f.hom (0 : ↥A) = (0 : ↥e.E) := f.hom.map_zero
  have h3 : (3 : ZMod 9) = 0 := by
    change (3 : ↥e.E) = (0 : ↥e.E)
    exact hnat.symm.trans (hm.trans hzero)
  exact (by decide : (3 : ZMod 9) ≠ 0) h3

/-- Pullback retains the nonzero kernel element three and its frame one. -/
theorem retained_kernel_values : P.kerIso firstKernel = (1 : ZMod 3) ∧
    (e.basePullbackFst first).hom firstKernel.val = (3 : ZMod 9) ∧ firstKernel.val ≠ 0 := by
  have hframe : P.kerIso firstKernel = (1 : ZMod 3) := by
    change P.kerIso (e.basePullbackKernelLift first three) = (1 : ZMod 3)
    exact (e.basePullback_kerIso_lift first three).trans
      SquareZeroZModNineBaerInverse.frame_three
  refine ⟨hframe, rfl, ?_⟩
  intro h
  have hm := congrArg (fun x : ↥P.E => (e.basePullbackFst first).hom x) h
  change (3 : ZMod 9) = 0 at hm
  exact (by decide : (3 : ZMod 9) ≠ 0) hm

private theorem first_mk_class_nonzero : (Quotient.mk' P : Exalcomm T Mfirst) ≠ 0 := by
  exact exalcomm_mk_ne_zero_of_natCast T Mfirst P 3 (by decide)
    (three_ne_zero_of_map (e.basePullbackFst first))

private theorem second_mk_class_nonzero : (Quotient.mk' Q : Exalcomm S Msecond) ≠ 0 := by
  exact exalcomm_mk_ne_zero_of_natCast S Msecond Q 3 (by decide)
    (three_ne_zero_of_map (P.basePullbackFst diagonal ≫ e.basePullbackFst first))

/-- The nonsplit extension has nonzero images under both base-class maps. -/
theorem base_class_images_nonzero : exalcommPullback first c ≠ 0 ∧
    exalcommPullback diagonal (exalcommPullback first c) ≠ 0 := by
  constructor
  · change exalcommPullback first (Quotient.mk' e) ≠ 0
    rw [exalcommPullback_mk]
    exact first_mk_class_nonzero
  · change exalcommPullback diagonal (exalcommPullback first (Quotient.mk' e)) ≠ 0
    rw [exalcommPullback_mk, exalcommPullback_mk]
    exact second_mk_class_nonzero

local instance : Module ↥T (Exalcomm T Mfirst) :=
  CommAlgCat.instModuleExalcomm T Mfirst

/-- The two unequal base coordinates act differently on the pulled-back class. -/
theorem restricted_scalar_values : ((1, 2) : ↥T) • firstClass = firstClass ∧
    ((0, 1) : ↥T) • firstClass = 0 := by
  have hkeep : ((1, 2) : ↥T) • firstClass = firstClass := by
    calc
      ((1, 2) : ↥T) • firstClass = (1 : ↥T) • firstClass :=
        exalcomm_smul_eq_of_coefficient (M := Mfirst) ((1, 2) : ↥T) 1 (by
          intro m
          change (1 : ZMod 3) • (show M.carrier from m) =
            (1 : ZMod 3) • (show M.carrier from m)
          rfl) firstClass
      _ = firstClass := _root_.one_smul ↥T firstClass
  have hkill : ((0, 1) : ↥T) • firstClass = 0 :=
    exalcomm_smul_eq_zero_of_coefficient (M := Mfirst) ((0, 1) : ↥T) (by
      intro m
      change (0 : ZMod 3) • (show M.carrier from m) = 0
      exact zero_smul (ZMod 3) (show M.carrier from m)) firstClass
  exact ⟨hkeep, hkill⟩

abbrev secondKernel := P.basePullbackKernelLift diagonal firstKernel
abbrev flattenedKernel :=
  (e.basePullbackCompositionHom first diagonal).hom secondKernel.val

/-- The composition map retains three and its frame, and its inverse recovers the pair. -/
theorem diagonal_kernel_composition_values : Q.kerIso secondKernel = (1 : ZMod 3) ∧
    flattenedKernel.val = ((3 : ZMod 9), (0 : ZMod 3)) ∧
    (e.basePullbackCompositionInv first diagonal).hom flattenedKernel = secondKernel.val := by
  refine ⟨(P.basePullback_kerIso_lift diagonal firstKernel).trans
    retained_kernel_values.1, ?_, ?_⟩
  · let x : ↥((e.basePullback first).basePullback diagonal).E := secondKernel.val
    exact (basePullbackCompositionHom_val e first diagonal x).trans rfl
  · apply P.basePullback_ext diagonal
    · apply e.basePullback_ext first
      · rfl
      · rfl
    · rfl

/-- Successive pullback recovers the original class through the coefficient composition
and identity isomorphisms. -/
theorem diagonal_class_returns_original :
    exalcommPushout returnCoefficient
      (exalcommPushout compositionCoefficient
        (exalcommPullback diagonal (exalcommPullback first c))) = c := by
  calc
    _ = exalcommPushout returnCoefficient (exalcommPullback (diagonal ≫ first) c) :=
      congrArg (exalcommPushout returnCoefficient) (exalcommPullback_comp first diagonal c)
    _ = c := by
      have h (f : S ⟶ S) (hf : f = 𝟙 S) :
          exalcommPushout (M := (ModuleCat.restrictScalars f.hom.toRingHom).obj M) (N := M)
            (ModuleCat.restrictScalarsId'App f.hom.toRingHom (by rw [hf]; rfl) M).hom.hom
            (exalcommPullback f c) = c := by
        subst f
        exact exalcommPullback_id c
      exact h (diagonal ≫ first) diagonal_first

abbrev Sfour := SquareZeroZModFour.S
abbrev Tfour : CommAlgCat ℤ := CommAlgCat.of ℤ (ZMod 2 × ZMod 2)
abbrev firstFour : Tfour ⟶ Sfour :=
  CommAlgCat.ofHom (AlgHom.fst ℤ (ZMod 2) (ZMod 2))
abbrev Mfour :=
  (ModuleCat.restrictScalars firstFour.hom.toRingHom).obj SquareZeroZModFour.M
abbrev Pfour := SquareZeroZModFour.extension.basePullback firstFour
abbrev cfour := SquareZeroZModFourBaerGroup.nonsplitClass

/-- The ℤ/4 → ℤ/2 class stays nonzero with zero group double after base pullback. -/
theorem four_base_image_nonzero_two_torsion : exalcommPullback firstFour cfour ≠ 0 ∧
    exalcommPullback firstFour cfour + exalcommPullback firstFour cfour = 0 := by
  constructor
  · change exalcommPullback firstFour (Quotient.mk' SquareZeroZModFour.extension) ≠ 0
    rw [exalcommPullback_mk]
    apply exalcomm_mk_ne_zero_of_natCast Tfour Mfour Pfour 2 (by decide)
    intro h
    let p : Pfour.E ⟶ SquareZeroZModFour.extension.E :=
      SquareZeroZModFour.extension.basePullbackFst firstFour
    have hm := congrArg p.hom h
    have hnat : p.hom (2 : ↥Pfour.E) = (2 : ↥SquareZeroZModFour.extension.E) :=
      _root_.map_natCast p.hom 2
    have h2 : (2 : ZMod 4) = 0 := by
      change (2 : ↥SquareZeroZModFour.extension.E) = 0
      exact hnat.symm.trans (hm.trans p.hom.map_zero)
    exact (by decide : (2 : ZMod 4) ≠ 0) h2
  · let f := exalcommPullbackHom (M := SquareZeroZModFour.M) firstFour
    change f cfour + f cfour = 0
    calc
      f cfour + f cfour = f (cfour + cfour) := (f.map_add cfour cfour).symm
      _ = f 0 := congrArg f SquareZeroZModFourBaerGroup.nonsplitClass_add_self
      _ = 0 := f.map_zero

end MathlibExtTest.SquareZeroBasePullbackValues
