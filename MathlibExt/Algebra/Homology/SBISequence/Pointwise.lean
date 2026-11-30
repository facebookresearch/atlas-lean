/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.SBISequence.Limits
public import Mathlib.CategoryTheory.Limits.Creates

/-!
# Pointwise universal properties and creation for SBI diagrams

The actual cocone of the existing SBI colimit is universal. Together with the
limit cone, this gives preservation by both ordinary and cyclic evaluation.

The joint term functor retains both families in a native discrete functor
category. It is faithful and reflects isomorphisms. Native pointwise evaluation
proves its preservation, and the native reflection/preservation creation helper
then creates the specified limits and colimits. Fullness and a desired
comparison isomorphism are not inputs. A single degree evaluation is not
claimed to create the whole SBI diagram.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

universe u v j j'

namespace CategoryTheory.NatSBIDiagram

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {J : Type j} [Category.{j'} J]

/-- Actual component colimit cocones determine the universal property of an SBI cocone. -/
def isColimitOfEvaluations {K : J ⥤ NatSBIDiagram (A := C)} (c : Cocone K)
    (hH : ∀ n : ℕ, IsColimit ((evalH n).mapCocone c))
    (hHC : ∀ n : ℕ, IsColimit ((evalHC n).mapCocone c)) : IsColimit c where
  desc s :=
    { hMap n := (hH n).desc ((evalH n).mapCocone s)
      hcMap n := (hHC n).desc ((evalHC n).mapCocone s)
      I_naturality n := by
        apply (hH n).hom_ext
        intro r
        change (c.ι.app r).hMap n ≫
            (c.pt.I n ≫ (hHC n).desc ((evalHC n).mapCocone s)) =
          (c.ι.app r).hMap n ≫ ((hH n).desc ((evalH n).mapCocone s) ≫ s.pt.I n)
        rw [← Category.assoc, ← (c.ι.app r).I_naturality, Category.assoc,
          (hHC n).fac ((evalHC n).mapCocone s) r]
        rw [← Category.assoc, (hH n).fac ((evalH n).mapCocone s) r]
        exact (s.ι.app r).I_naturality n
      S_naturality n := by
        apply (hHC (n + 2)).hom_ext
        intro r
        change (c.ι.app r).hcMap (n + 2) ≫
            (c.pt.S n ≫ (hHC n).desc ((evalHC n).mapCocone s)) =
          (c.ι.app r).hcMap (n + 2) ≫
            ((hHC (n + 2)).desc ((evalHC (n + 2)).mapCocone s) ≫ s.pt.S n)
        rw [← Category.assoc, ← (c.ι.app r).S_naturality, Category.assoc,
          (hHC n).fac ((evalHC n).mapCocone s) r]
        rw [← Category.assoc, (hHC (n + 2)).fac ((evalHC (n + 2)).mapCocone s) r]
        exact (s.ι.app r).S_naturality n
      B_naturality n := by
        apply (hHC n).hom_ext
        intro r
        change (c.ι.app r).hcMap n ≫
            (c.pt.B n ≫ (hH (n + 1)).desc ((evalH (n + 1)).mapCocone s)) =
          (c.ι.app r).hcMap n ≫
            ((hHC n).desc ((evalHC n).mapCocone s) ≫ s.pt.B n)
        rw [← Category.assoc, ← (c.ι.app r).B_naturality, Category.assoc,
          (hH (n + 1)).fac ((evalH (n + 1)).mapCocone s) r]
        rw [← Category.assoc, (hHC n).fac ((evalHC n).mapCocone s) r]
        exact (s.ι.app r).B_naturality n }
  fac s r := by
    apply hom_ext
    · intro n; exact (hH n).fac ((evalH n).mapCocone s) r
    · intro n; exact (hHC n).fac ((evalHC n).mapCocone s) r
  uniq s m w := by
    apply hom_ext
    · intro n
      exact (hH n).uniq ((evalH n).mapCocone s) (m.hMap n)
        (fun r => congrArg (fun f => f.hMap n) (w r))
    · intro n
      exact (hHC n).uniq ((evalHC n).mapCocone s) (m.hcMap n)
        (fun r => congrArg (fun f => f.hcMap n) (w r))

section Colimits

variable [HasColimitsOfShape J C]

/-- The native injections of the existing SBI colimit form an actual cocone. -/
def colimitCocone (K : J ⥤ NatSBIDiagram (A := C)) : Cocone K where
  pt := colimitDiagram K
  ι :=
    { app := ιColimit K
      naturality := fun {r s} f => by
        apply hom_ext
        · intro n
          change (K.map f).hMap n ≫ colimit.ι (K ⋙ evalH n) s =
            colimit.ι (K ⋙ evalH n) r ≫ (𝟙 _)
          rw [Category.comp_id]
          exact colimit.w (K ⋙ evalH n) f
        · intro n
          change (K.map f).hcMap n ≫ colimit.ι (K ⋙ evalHC n) s =
            colimit.ι (K ⋙ evalHC n) r ≫ (𝟙 _)
          rw [Category.comp_id]
          exact colimit.w (K ⋙ evalHC n) f }

/-- Evaluating the ordinary SBI injection cocone gives a native colimit cocone. -/
def colimitCoconeEvaluationH (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    IsColimit ((evalH n).mapCocone (colimitCocone K)) :=
  IsColimit.ofIsoColimit (colimit.isColimit (K ⋙ evalH n))
    (Cocone.ext (Iso.refl _) (by intro r; simp))

/-- Evaluating the cyclic SBI injection cocone gives a native colimit cocone. -/
def colimitCoconeEvaluationHC (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    IsColimit ((evalHC n).mapCocone (colimitCocone K)) :=
  IsColimit.ofIsoColimit (colimit.isColimit (K ⋙ evalHC n))
    (Cocone.ext (Iso.refl _) (by intro r; simp))

/-- The existing SBI colimit diagram has its actual categorical universal property. -/
def colimitCoconeIsColimit (K : J ⥤ NatSBIDiagram (A := C)) :
    IsColimit (colimitCocone K) :=
  isColimitOfEvaluations (colimitCocone K)
    (colimitCoconeEvaluationH K) (colimitCoconeEvaluationHC K)

/-- Coefficient-category colimits of a fixed shape provide categorical SBI colimits. -/
instance : HasColimitsOfShape J (NatSBIDiagram (A := C)) where
  has_colimit K := HasColimit.mk ⟨colimitCocone K, colimitCoconeIsColimit K⟩

/-- The native chosen categorical SBI colimit is the existing assembled colimit diagram. -/
def categoricalColimitIso (K : J ⥤ NatSBIDiagram (A := C)) :
    Limits.colimit K ≅ colimitDiagram K :=
  (colimit.isColimit K).coconePointUniqueUpToIso (colimitCoconeIsColimit K)

/-- The native chosen SBI-colimit comparison follows each actual stage injection. -/
@[reassoc]
theorem categorical_colimit_iso_ι (K : J ⥤ NatSBIDiagram (A := C)) (r : J) :
    Limits.colimit.ι K r ≫ (categoricalColimitIso K).hom = ιColimit K r := by
  change Limits.colimit.ι K r ≫ (colimit.isColimit K).desc (colimitCocone K) = ιColimit K r
  exact (colimit.isColimit K).fac (colimitCocone K) r

/-- An actual compatible SBI cocone gives the native universal descent map. -/
def colimitDesc {K : J ⥤ NatSBIDiagram (A := C)} (s : Cocone K) : colimitDiagram K ⟶ s.pt :=
  (colimitCoconeIsColimit K).desc s

/-- The descent map follows each actual SBI stage injection. -/
@[reassoc]
theorem ι_colimit_desc {K : J ⥤ NatSBIDiagram (A := C)} (s : Cocone K) (r : J) :
    ιColimit K r ≫ colimitDesc s = s.ι.app r := (colimitCoconeIsColimit K).fac s r

/-- The native categorical SBI descent agrees with the assembled descent map. -/
@[reassoc]
theorem categorical_colimit_iso_desc {K : J ⥤ NatSBIDiagram (A := C)} (s : Cocone K) :
    (categoricalColimitIso K).hom ≫ colimitDesc s = Limits.colimit.desc K s := by
  apply colimit.hom_ext
  intro r
  rw [← Category.assoc, categorical_colimit_iso_ι, ι_colimit_desc, colimit.ι_desc]

/-- The ordinary descent component is the existing native component descent. -/
@[simp]
theorem colimit_desc_hMap {K : J ⥤ NatSBIDiagram (A := C)} (s : Cocone K) (n : ℕ) :
    (colimitDesc s).hMap n = colimit.desc (K ⋙ evalH n) ((evalH n).mapCocone s) := by
  apply colimit.hom_ext
  intro r
  exact (congrArg (fun f => f.hMap n) (ι_colimit_desc s r)).trans (colimit.ι_desc _ r).symm

/-- The cyclic descent component is the existing native component descent. -/
@[simp]
theorem colimit_desc_hcMap {K : J ⥤ NatSBIDiagram (A := C)} (s : Cocone K) (n : ℕ) :
    (colimitDesc s).hcMap n = colimit.desc (K ⋙ evalHC n) ((evalHC n).mapCocone s) := by
  apply colimit.hom_ext
  intro r
  exact (congrArg (fun f => f.hcMap n) (ι_colimit_desc s r)).trans (colimit.ι_desc _ r).symm

/-- SBI maps from the assembled colimit are determined by all stage injections. -/
theorem colimit_hom_ext (K : J ⥤ NatSBIDiagram (A := C))
    {X : NatSBIDiagram (A := C)} {f g : colimitDiagram K ⟶ X}
    (h : ∀ r : J, ιColimit K r ≫ f = ιColimit K r ≫ g) : f = g :=
  (colimitCoconeIsColimit K).hom_ext h

/-- Descent through the SBI colimit follows an actual transformation of indexed diagrams. -/
@[reassoc]
theorem colimit_desc_map {K L : J ⥤ NatSBIDiagram (A := C)} (τ : K ⟶ L) (s : Cocone L) :
    colimitFunctor.map τ ≫ colimitDesc s = colimitDesc ((Cocone.precompose τ).obj s) := by
  apply colimit_hom_ext K
  intro r
  rw [← Category.assoc, ι_colimit_map, Category.assoc, ι_colimit_desc, ι_colimit_desc]
  rfl

end Colimits

/-- The joint term functor retains both ordinary and cyclic families
in a native functor category. -/
def termsFunctor : NatSBIDiagram (A := C) ⥤ (Discrete (Bool × ℕ) ⥤ C) where
  obj X := Discrete.functor (fun p => if p.1 then X.HC p.2 else X.H p.2)
  map f := Discrete.natTrans (fun p => by
    rcases p with ⟨⟨b, n⟩⟩
    cases b
    · exact f.hMap n
    · exact f.hcMap n)
  map_id X := by
    apply NatTrans.ext
    intro p
    rcases p with ⟨⟨b, n⟩⟩
    cases b <;> rfl
  map_comp f g := by
    apply NatTrans.ext
    intro p
    rcases p with ⟨⟨b, n⟩⟩
    cases b <;> rfl

/-- Forgetting the SBI operations retains all component morphisms, hence is faithful. -/
instance : (termsFunctor (C := C)).Faithful where
  map_injective h := by
    apply hom_ext
    · intro n; exact congrArg (fun f => f.app ⟨(false, n)⟩) h
    · intro n; exact congrArg (fun f => f.app ⟨(true, n)⟩) h

/-- The joint term functor reflects isomorphisms by the existing SBI component criterion. -/
instance : (termsFunctor (C := C)).ReflectsIsomorphisms where
  reflects f := by
    intro hf
    letI := hf
    letI : ∀ n : ℕ, IsIso (f.hMap n) := fun n =>
      inferInstanceAs (IsIso (((evaluation (Discrete (Bool × ℕ)) C).obj ⟨(false, n)⟩).map
        (termsFunctor.map f)))
    letI : ∀ n : ℕ, IsIso (f.hcMap n) := fun n =>
      inferInstanceAs (IsIso (((evaluation (Discrete (Bool × ℕ)) C).obj ⟨(true, n)⟩).map
        (termsFunctor.map f)))
    exact Hom.isIso_of_components f

section LimitPreservation

variable [HasLimitsOfShape J C]

/-- Ordinary evaluation preserves the actual specified-shape SBI limits. -/
instance (n : ℕ) : PreservesLimitsOfShape J (evalH (A := C) n) where
  preservesLimit {K} := preservesLimit_of_preserves_limit_cone
    (limitConeIsLimit K) (limitConeEvaluationH K n)

/-- Cyclic evaluation preserves the actual specified-shape SBI limits. -/
instance (n : ℕ) : PreservesLimitsOfShape J (evalHC (A := C) n) where
  preservesLimit {K} := preservesLimit_of_preserves_limit_cone
    (limitConeIsLimit K) (limitConeEvaluationHC K n)

/-- Native joint evaluation proves preservation by the joint term functor. -/
instance : PreservesLimitsOfShape J (termsFunctor (C := C)) where
  preservesLimit {K} :=
    { preserves := fun {c} hc => ⟨evaluationJointlyReflectsLimits _ (fun p => by
        rcases p with ⟨⟨b, n⟩⟩
        cases b
        · change IsLimit ((evalH n).mapCone c)
          exact isLimitOfPreserves (evalH n) hc
        · change IsLimit ((evalHC n).mapCone c)
          exact isLimitOfPreserves (evalHC n) hc)⟩ }

/-- The universal property of an SBI cone is equivalent to the two component properties. -/
theorem isLimit_iff_evaluations {K : J ⥤ NatSBIDiagram (A := C)} (c : Cone K) :
    Nonempty (IsLimit c) ↔
      (∀ n : ℕ, Nonempty (IsLimit ((evalH n).mapCone c))) ∧
      (∀ n : ℕ, Nonempty (IsLimit ((evalHC n).mapCone c))) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨fun n => ⟨isLimitOfPreserves (evalH n) h⟩,
      fun n => ⟨isLimitOfPreserves (evalHC n) h⟩⟩
  · rintro ⟨hH, hHC⟩
    exact ⟨isLimitOfEvaluations c (fun n => Classical.choice (hH n))
      (fun n => Classical.choice (hHC n))⟩

/-- The joint term functor creates the actual specified-shape limits.
The native helper requires reflection, existence and preservation, not fullness. -/
instance : CreatesLimitsOfShape J (termsFunctor (C := C)) where
  CreatesLimit := createsLimitOfReflectsIsomorphismsOfPreserves

/-- The assembled SBI terms compare with the native limit of the actual joint term diagram. -/
def jointLimitIso (K : J ⥤ NatSBIDiagram (A := C)) :
    termsFunctor.obj (limitDiagram K) ≅ Limits.limit (K ⋙ termsFunctor) :=
  termsFunctor.mapIso (categoricalLimitIso K).symm ≪≫ preservesLimitIso termsFunctor K

/-- An independently formed joint cone lift follows the actual SBI cone lift. -/
@[reassoc]
theorem joint_limit_iso_lift {K : J ⥤ NatSBIDiagram (A := C)} (s : Cone K) :
    termsFunctor.map (limitLift s) ≫ (jointLimitIso K).hom =
      Limits.limit.lift (K ⋙ termsFunctor) (termsFunctor.mapCone s) := by
  rw [← categorical_limit_iso_lift s]
  simp only [jointLimitIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.map_comp, Category.assoc]
  rw [← Category.assoc (termsFunctor.map (categoricalLimitIso K).hom)
    (termsFunctor.map (categoricalLimitIso K).inv)]
  rw [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id, Category.id_comp]
  exact lift_comp_preservesLimitIso_hom termsFunctor K s

end LimitPreservation

section ColimitPreservation

variable [HasColimitsOfShape J C]

/-- Ordinary evaluation preserves the actual specified-shape SBI colimits. -/
instance (n : ℕ) : PreservesColimitsOfShape J (evalH (A := C) n) where
  preservesColimit {K} := preservesColimit_of_preserves_colimit_cocone
    (colimitCoconeIsColimit K) (colimitCoconeEvaluationH K n)

/-- Cyclic evaluation preserves the actual specified-shape SBI colimits. -/
instance (n : ℕ) : PreservesColimitsOfShape J (evalHC (A := C) n) where
  preservesColimit {K} := preservesColimit_of_preserves_colimit_cocone
    (colimitCoconeIsColimit K) (colimitCoconeEvaluationHC K n)

/-- Native joint evaluation proves colimit preservation by the joint term functor. -/
instance : PreservesColimitsOfShape J (termsFunctor (C := C)) where
  preservesColimit {K} :=
    { preserves := fun {c} hc => ⟨evaluationJointlyReflectsColimits _ (fun p => by
        rcases p with ⟨⟨b, n⟩⟩
        cases b
        · change IsColimit ((evalH n).mapCocone c)
          exact isColimitOfPreserves (evalH n) hc
        · change IsColimit ((evalHC n).mapCocone c)
          exact isColimitOfPreserves (evalHC n) hc)⟩ }

/-- The universal property of an SBI cocone is equivalent to the two component properties. -/
theorem isColimit_iff_evaluations {K : J ⥤ NatSBIDiagram (A := C)} (c : Cocone K) :
    Nonempty (IsColimit c) ↔
      (∀ n : ℕ, Nonempty (IsColimit ((evalH n).mapCocone c))) ∧
      (∀ n : ℕ, Nonempty (IsColimit ((evalHC n).mapCocone c))) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨fun n => ⟨isColimitOfPreserves (evalH n) h⟩,
      fun n => ⟨isColimitOfPreserves (evalHC n) h⟩⟩
  · rintro ⟨hH, hHC⟩
    exact ⟨isColimitOfEvaluations c (fun n => Classical.choice (hH n))
      (fun n => Classical.choice (hHC n))⟩

/-- The joint term functor creates the actual specified-shape colimits. -/
instance : CreatesColimitsOfShape J (termsFunctor (C := C)) where
  CreatesColimit := createsColimitOfReflectsIsomorphismsOfPreserves

/-- The assembled SBI terms compare with the native colimit of the actual joint term diagram. -/
def jointColimitIso (K : J ⥤ NatSBIDiagram (A := C)) :
    termsFunctor.obj (colimitDiagram K) ≅ Limits.colimit (K ⋙ termsFunctor) :=
  termsFunctor.mapIso (categoricalColimitIso K).symm ≪≫ preservesColimitIso termsFunctor K

/-- The native joint colimit comparison follows every actual SBI stage injection. -/
@[reassoc]
theorem joint_colimit_iso_ι (K : J ⥤ NatSBIDiagram (A := C)) (r : J) :
    termsFunctor.map (ιColimit K r) ≫ (jointColimitIso K).hom =
      Limits.colimit.ι (K ⋙ termsFunctor) r := by
  have h : ιColimit K r ≫ (categoricalColimitIso K).inv = Limits.colimit.ι K r := by
    rw [← categorical_colimit_iso_ι K r, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  calc
    _ = termsFunctor.map (ιColimit K r ≫ (categoricalColimitIso K).inv) ≫
        (preservesColimitIso termsFunctor K).hom := by
      simp only [jointColimitIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
        Functor.map_comp, Category.assoc]
    _ = termsFunctor.map (Limits.colimit.ι K r) ≫
        (preservesColimitIso termsFunctor K).hom := by rw [h]
    _ = _ := ι_preservesColimitIso_hom (G := termsFunctor) (F := K) r

/-- An independently formed native joint descent follows the actual SBI descent. -/
@[reassoc]
theorem joint_colimit_iso_desc {K : J ⥤ NatSBIDiagram (A := C)} (s : Cocone K) :
    (jointColimitIso K).hom ≫
        Limits.colimit.desc (K ⋙ termsFunctor) (termsFunctor.mapCocone s) =
      termsFunctor.map (colimitDesc s) := by
  rw [← preservesColimitIso_inv_comp_desc termsFunctor K s]
  simp only [jointColimitIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp, ← categorical_colimit_iso_desc s, Iso.inv_hom_id_assoc]

end ColimitPreservation

end CategoryTheory.NatSBIDiagram
