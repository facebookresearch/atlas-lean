/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyComposition
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Localized composition and actual K-projective lifts

Hom-complex cohomology composition maps to native localized shifted
composition. The degree identification is the native shift-add order;
there is no additional product sign. These formulas hold for integer
degrees, independently of the characteristic of a coefficient ring.

Postcomposition by a quasi-isomorphism is bijective on cohomology when
the source is K-projective. This supplies actual representatives in a
resolution, without a global replacement-existence assumption.
-/

@[expose] public section
noncomputable section

open CategoryTheory Localization

universe w v u

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L M : CochainComplex C ℤ} {a b c : ℤ}

namespace Cocycle

/-- Native integer-degree cocycle composition represents shifted composition without a new sign. -/
theorem equivHomShift_symm_comp (x : Cocycle K L a) (y : Cocycle L M b)
    (h : a + b = c) :
    equivHomShift.symm (x.comp y h) =
      (equivHomShift.symm x).comp (equivHomShift.symm y) (by omega) := by
  simpa only [AddEquiv.apply_symm_apply] using
    (shiftedHomComp_equivHomShift_symm y (equivHomShift.symm x)
      (show b + a = c by omega)).symm

end Cocycle

namespace CohomologyClass

section Small

variable
  [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K L]
  [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ L M]
  [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K M]
  [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ M M]

/-- Localization carries the descended product to native shifted composition. -/
theorem toSmallShiftedHom_comp (x : CohomologyClass K L a)
    (y : CohomologyClass L M b) (h : a + b = c) :
    (x.comp y h).toSmallShiftedHom =
      x.toSmallShiftedHom.comp y.toSmallShiftedHom (by omega) := by
  let := HasDerivedCategory.standard C
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨y, rfl⟩ := y.mk_surjective
  apply (SmallShiftedHom.equiv _ DerivedCategory.Q).injective
  simp only [comp_mk_mk, equiv_toSmallShiftedHom_mk, SmallShiftedHom.equiv_comp]
  rw [Cocycle.equivHomShift_symm_comp, ShiftedHom.map_comp]

/-- Actual postcomposition is the degree-zero localized product. -/
theorem toSmallShiftedHom_postcomp (x : CohomologyClass K L a) (f : L ⟶ M) :
    (x.postcomp f).toSmallShiftedHom =
      x.toSmallShiftedHom.comp (SmallShiftedHom.mk₀ _ 0 rfl f) (zero_add a) := by
  let := HasDerivedCategory.standard C
  obtain ⟨x, rfl⟩ := x.mk_surjective
  apply (SmallShiftedHom.equiv _ DerivedCategory.Q).injective
  simp only [postcomp_mk, equiv_toSmallShiftedHom_mk, SmallShiftedHom.equiv_comp,
    SmallShiftedHom.equiv_mk₀]
  rw [Cocycle.equivHomShift_symm_postcomp, ← ShiftedHom.comp_mk₀ _ 0 rfl,
    ShiftedHom.map_comp, ShiftedHom.map_mk₀]

/-- Actual precomposition is the degree-zero localized product on the source. -/
theorem toSmallShiftedHom_precomp (x : CohomologyClass L M a) (f : K ⟶ L) :
    (x.precomp f).toSmallShiftedHom =
      (SmallShiftedHom.mk₀ _ 0 rfl f).comp x.toSmallShiftedHom (add_zero a) := by
  let := HasDerivedCategory.standard C
  obtain ⟨x, rfl⟩ := x.mk_surjective
  apply (SmallShiftedHom.equiv _ DerivedCategory.Q).injective
  simp only [precomp_mk, equiv_toSmallShiftedHom_mk, SmallShiftedHom.equiv_comp,
    SmallShiftedHom.equiv_mk₀]
  rw [Cocycle.equivHomShift_symm_precomp, ← ShiftedHom.mk₀_comp 0 rfl,
    ShiftedHom.map_comp, ShiftedHom.map_mk₀]

/-- The native localized degree-zero classes retain actual complex composition. -/
theorem smallShiftedHom_mk₀_comp (f : K ⟶ L) (g : L ⟶ M) :
    (SmallShiftedHom.mk₀ (HomologicalComplex.quasiIso C (.up ℤ)) 0 rfl f).comp
      (SmallShiftedHom.mk₀ _ 0 rfl g) (zero_add 0) =
        SmallShiftedHom.mk₀ _ 0 rfl (f ≫ g) := by
  let := HasDerivedCategory.standard C
  apply (SmallShiftedHom.equiv _ DerivedCategory.Q).injective
  simp only [SmallShiftedHom.equiv_comp, SmallShiftedHom.equiv_mk₀,
    ShiftedHom.mk₀_comp_mk₀, Functor.map_comp]

end Small

/-- The standard derived category supplies internal smallness without restricting public worlds. -/
private theorem standardSmall (K L : CochainComplex C ℤ) :
    HasSmallLocalizedShiftedHom.{max u v}
      (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K L := by
  let := HasDerivedCategory.standard C
  refine (hasSmallLocalizedShiftedHom_iff
    (W := HomologicalComplex.quasiIso C (.up ℤ)) (M := ℤ)
    (X := K) (Y := L) DerivedCategory.Q).2 ?_
  intro a b
  infer_instance

/-- A K-projective source admits a unique cohomology lift through an actual quasi-isomorphism. -/
theorem postcomp_bijective_of_quasiIso [K.IsKProjective] (f : L ⟶ M) [QuasiIso f]
    (n : ℤ) : Function.Bijective (fun x : CohomologyClass K L n => x.postcomp f) := by
  let := standardSmall K L
  let := standardSmall L M
  let := standardSmall K M
  let := standardSmall M L
  let := standardSmall L L
  let := standardSmall M M
  let eL := equivOfIsKProjective.{max u v} (K := K) (L := L) (n := n)
  let eM := equivOfIsKProjective.{max u v} (K := K) (L := M) (n := n)
  let p := SmallShiftedHom.postcompEquiv.{max u v} f
    (show HomologicalComplex.quasiIso C (.up ℤ) f by
      rw [HomologicalComplex.mem_quasiIso_iff]
      infer_instance) (a := n)
  let e := eL.trans (p.trans eM.symm)
  have he (x : CohomologyClass K L n) : e x = x.postcomp f := by
    apply eM.injective
    change eM (eM.symm (p (eL x))) = eM (x.postcomp f)
    rw [eM.apply_symm_apply]
    exact (toSmallShiftedHom_postcomp x f).symm
  convert e.bijective using 1
  funext x
  exact he x

/-- The actual quasi-isomorphism induces an additive cohomology equivalence. -/
def postcompEquivOfQuasiIso [K.IsKProjective] (f : L ⟶ M) [QuasiIso f]
    (n : ℤ) : CohomologyClass K L n ≃+ CohomologyClass K M n :=
  AddEquiv.ofBijective (postcompAddMonoidHom f n) (postcomp_bijective_of_quasiIso f n)

@[simp]
theorem postcompEquivOfQuasiIso_apply [K.IsKProjective] (f : L ⟶ M) [QuasiIso f]
    (n : ℤ) (x : CohomologyClass K L n) : postcompEquivOfQuasiIso f n x = x.postcomp f := rfl

/-- The inverse equivalence is an actual lift, characterized by postcomposition. -/
@[simp]
theorem postcompEquivOfQuasiIso_symm_postcomp [K.IsKProjective] (f : L ⟶ M) [QuasiIso f]
    (n : ℤ) (x : CohomologyClass K M n) :
    ((postcompEquivOfQuasiIso f n).symm x).postcomp f = x :=
  (postcompEquivOfQuasiIso f n).apply_symm_apply x

end CohomologyClass
end CochainComplex.HomComplex
