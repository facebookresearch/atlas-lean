/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Coequalizers

/-!
# Kernel pairs of equivalence relations in sheaves of sets

An internal equivalence relation in sheaves of sets is the kernel pair of its coequalizer.
For presheaves, this follows by evaluating at each object and taking the quotient of a set by
an equivalence relation. Sheafification preserves the pullback square and the coequalizer.
-/

public noncomputable section

namespace CategoryTheory.Sheaf

open Limits

universe w

private theorem typeKernel {R X : Type w} (f g : R ⟶ X) (e : EquivalenceRelation f g) :
    IsPullback f g (coequalizer.π f g) (coequalizer.π f g) := by
  refine (Types.isPullback_iff _ _ _ _).2 ⟨coequalizer.condition _ _, ?_, ?_⟩
  · rintro a b ⟨ha, hb⟩
    have : (↾(fun _ : PUnit.{w+1} ↦ a)) = (↾(fun _ : PUnit.{w+1} ↦ b)) :=
      e.right_cancellation _ _ (by ext; exact ha) (by ext; exact hb)
    exact ConcreteCategory.congr_hom this PUnit.unit
  · intro x y h
    have h' : Function.Coequalizer.mk f g x = Function.Coequalizer.mk f g y := by
      simpa using congrArg (Types.coequalizerIso f g).hom h
    apply (TypeCat.equivalence_of_equivalenceRelation e).eqvGen_iff.mp
    apply Relation.EqvGen.mono _ _ _ (Quot.eqvGen_exact h')
    rintro _ _ ⟨a⟩
    exact ⟨a, rfl, rfl⟩

private def mapRelation {C D : Type*} [Category C] [Category D]
    {R X : C} {f g : R ⟶ X} (e : EquivalenceRelation f g) (F : C ⥤ D)
    [JointlyMono₂ (F.map f) (F.map g)] [PreservesLimitsOfShape WalkingCospan F] :
    EquivalenceRelation (F.map f) (F.map g) where
  __ := e.toReflexiveRelation.map F
  __ := e.toSymmetricRelation.map F
  __ := e.toTransitiveRelation.map F

private theorem mappedJointlyMono {C D : Type*} [Category C] [Category D]
    {R X : C} [HasBinaryProduct X X] {f g : R ⟶ X} (h : JointlyMono₂ f g)
    (F : C ⥤ D) [F.PreservesMonomorphisms] [PreservesLimit (pair X X) F] :
    JointlyMono₂ (F.map f) (F.map g) where
  right_cancellation {Z} a b h₁ h₂ := by
    let : Mono (prod.lift f g) := ⟨fun u v huv ↦ h.right_cancellation u v
      (by simpa using congrArg (· ≫ prod.fst) huv)
      (by simpa using congrArg (· ≫ prod.snd) huv)⟩
    apply (cancel_mono (F.map (prod.lift f g))).1
    apply (cancel_mono (prodComparison F X X)).1
    apply prod.hom_ext
    · simpa only [Category.assoc, prodComparison_fst, ← F.map_comp, prod.lift_fst] using h₁
    · simpa only [Category.assoc, prodComparison_snd, ← F.map_comp, prod.lift_snd] using h₂

private theorem presheafKernel {C : Type*} [Category* C] {R X : C ⥤ Type w}
    (f g : R ⟶ X) (e : EquivalenceRelation f g) :
    IsPullback f g (coequalizer.π f g) (coequalizer.π f g) := by
  apply IsPullback.of_forall_isPullback_app
  intro U
  let F := (evaluation C (Type w)).obj U
  let := mappedJointlyMono e.toJointlyMono₂ F
  let E := mapRelation e F
  have h := typeKernel (F.map f) (F.map g) E
  let z := PreservesCoequalizer.iso F f g
  apply h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) z
  · simp [F]
  · simp [F]
  · simpa [F, z] using (ι_comp_coequalizerComparison f g F)
  · simpa [F, z] using (ι_comp_coequalizerComparison f g F)

/-- On a site with sheafification for `Type w`, an internal equivalence relation `f, g : R ⟶ X`
of sheaves of sets is the kernel pair of the quotient map `X ⟶ coequalizer f g`. -/
theorem isKernelPair_coequalizer_π {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J (Type w)] {R X : Sheaf J (Type w)} (f g : R ⟶ X)
    (e : EquivalenceRelation f g) :
    IsKernelPair (coequalizer.π f g) f g := by
  let U := sheafToPresheaf J (Type w)
  let F := presheafToSheaf J (Type w)
  let := mappedJointlyMono e.toJointlyMono₂ U
  let q := coequalizer.π (U.map f) (U.map g)
  have h := F.map_isPullback (presheafKernel (U.map f) (U.map g) (mapRelation e U))
  let η := sheafificationNatIso J (Type w)
  let q₁ := (η.app X).hom ≫ F.map q
  have h₁ : IsPullback f g q₁ q₁ := by
    apply h.of_iso (η.app R).symm (η.app X).symm (η.app X).symm (Iso.refl _)
    · exact η.inv.naturality f
    · exact η.inv.naturality g
    · simp [q₁, q]
    · simp [q₁, q]
  let i := PreservesCoequalizer.iso F (U.map f) (U.map g)
  let j : coequalizer (F.map (U.map f)) (F.map (U.map g)) ≅ coequalizer f g :=
    HasColimit.isoOfNatIso (parallelPair.ext (η.app R).symm (η.app X).symm
      (η.inv.naturality f) (η.inv.naturality g))
  have hq : q₁ ≫ (i.symm ≪≫ j).hom = coequalizer.π f g := by
    simp only [q₁, q, Iso.trans_hom, Iso.symm_hom, Category.assoc, i,
      map_π_preserves_coequalizer_inv_assoc]
    change (η.app X).hom ≫ coequalizer.π (F.map (U.map f)) (F.map (U.map g)) ≫ j.hom = _
    change (η.app X).hom ≫ colimit.ι (parallelPair (F.map (U.map f)) (F.map (U.map g)))
      WalkingParallelPair.one ≫ j.hom = coequalizer.π f g
    dsimp only [j]
    rw [HasColimit.ι_isoOfNatIso_hom]
    change (η.app X).hom ≫ (η.app X).inv ≫ coequalizer.π f g = _
    simp
  exact h₁.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (i.symm ≪≫ j)
    (by simp) (by simp) (by simpa using hq) (by simpa using hq)

end CategoryTheory.Sheaf
