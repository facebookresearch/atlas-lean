/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidSliceSites
public import Mathlib.CategoryTheory.EquivalenceRelation
import Mathlib.CategoryTheory.Limits.Types.Coequalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# The kernel pair of a diamond presentation

An internal equivalence relation in sheaves of sets is effective. Before sheafification,
its coequalizer and kernel-pair square are computed at each test object. Sheafification
preserves that square and the coequalizer. For a diamond presentation this identifies
the given pro-étale relation with the kernel pair of its quotient map.

Reference: P. Scholze, *Étale cohomology of diamonds*, Proposition 11.3(ii).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExt.AlgebraicGeometry.DiamondRelationKernelPair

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

private def mapRelation {C D : Type*} [Category C] [Category D] [HasBinaryProducts C]
    {R X : C} {f g : R ⟶ X} (e : EquivalenceRelation f g) (F : C ⥤ D)
    [JointlyMono₂ (F.map f) (F.map g)] [PreservesLimitsOfShape WalkingCospan F] :
    EquivalenceRelation (F.map f) (F.map g) where
  __ := e.toReflexiveRelation.map F
  __ := e.toSymmetricRelation.map F
  __ := e.toTransitiveRelation.map F

private theorem mappedJointlyMono {C D : Type*} [Category C] [Category D]
    [HasBinaryProducts C] [HasBinaryProducts D] {R X : C} {f g : R ⟶ X}
    [Mono (prod.lift f g)] (F : C ⥤ D) [PreservesFiniteLimits F] :
    JointlyMono₂ (F.map f) (F.map g) where
  right_cancellation {Z} a b h₁ h₂ := by
    apply (cancel_mono (F.map (prod.lift f g))).1
    apply (cancel_mono (prodComparison F X X)).1
    apply prod.hom_ext
    · simpa only [Category.assoc, prodComparison_fst, ← F.map_comp, prod.lift_fst] using h₁
    · simpa only [Category.assoc, prodComparison_snd, ← F.map_comp, prod.lift_snd] using h₂

private theorem presheafKernel {C : Type*} [Category* C] {R X : C ⥤ Type w}
    (f g : R ⟶ X) [Mono (prod.lift f g)] (e : EquivalenceRelation f g) :
    IsPullback f g (coequalizer.π f g) (coequalizer.π f g) := by
  apply IsPullback.of_forall_isPullback_app
  intro U
  let F := (evaluation C (Type w)).obj U
  let := mappedJointlyMono (f := f) (g := g) F
  let E := mapRelation e F
  have h := typeKernel (F.map f) (F.map g) E
  let z := PreservesCoequalizer.iso F f g
  apply h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) z
  · simp [F]
  · simp [F]
  · simpa [F, z] using (ι_comp_coequalizerComparison f g F)
  · simpa [F, z] using (ι_comp_coequalizerComparison f g F)

/-- An internal equivalence relation in sheaves of sets is the kernel pair of its coequalizer. -/
theorem sheafKernel {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J (Type w)] {R X : Sheaf J (Type w)} (f g : R ⟶ X)
    [Mono (prod.lift f g)] (e : EquivalenceRelation f g) :
    IsPullback f g (coequalizer.π f g) (coequalizer.π f g) := by
  let U := sheafToPresheaf J (Type w)
  let F := presheafToSheaf J (Type w)
  let := mappedJointlyMono (f := f) (g := g) U
  have hmono : Mono (prod.lift (U.map f) (U.map g)) := by
    constructor
    intro Z a b h
    apply JointlyMono₂.right_cancellation (p₁ := U.map f) (p₂ := U.map g)
    · simpa using congrArg (· ≫ prod.fst) h
    · simpa using congrArg (· ≫ prod.snd) h
  let := hmono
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

end MathlibExt.AlgebraicGeometry.DiamondRelationKernelPair

namespace WantedExt.AlgebraicGeometry.AnalyticDiamondification

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry PerfectoidSliceSites PerfectoidDiamondModels AffinePerfectoidVSite

/-- Let $p$ be a prime and $R \rightrightarrows X$ a representable pro-étale equivalence relation of
perfectoid spaces (`Relation p`), with quotient v-sheaf $X/R$, the coequalizer. Then the canonical
map from $R$ to the kernel pair $X \times_{X/R} X$ of the quotient map is an isomorphism. -/
theorem relationToKernelIsIso (p : ℕ) [Fact p.Prime] (R : Relation p) :
    IsIso (relationToKernel p R) := by
  obtain ⟨r, hr₁, hr₂⟩ := R.reflexivity
  obtain ⟨s, hs₁, hs₂⟩ := R.symmetry
  obtain ⟨t, ht₁, ht₂⟩ := R.transitivity
  let : Mono (prod.lift R.source R.target) := R.mono
  let e : EquivalenceRelation R.source R.target :=
    { right_cancellation := fun {_} a b h₁ h₂ ↦ (cancel_mono (prod.lift R.source R.target)).1
        (by simp only [prod.comp_lift, h₁, h₂])
      r := r, reflexivity₁ := hr₁, reflexivity₂ := hr₂
      s := s, symmetry₁ := hs₁, symmetry₂ := hs₂
      c := pullback.cone R.target R.source
      isLimit := pullback.isLimit R.target R.source
      t := t, transitivity₁ := ht₁, transitivity₂ := ht₂ }
  have h := DiamondRelationKernelPair.sheafKernel (topology p) R.source R.target e
  have eq : relationToKernel p R = h.isoPullback.hom := by
    apply pullback.hom_ext
    · exact (relationToKernel_fst p R).trans h.isoPullback_hom_fst.symm
    · exact (relationToKernel_snd p R).trans h.isoPullback_hom_snd.symm
  exact eq.symm ▸ (h.isoPullback.isIso_hom)

end WantedExt.AlgebraicGeometry.AnalyticDiamondification
