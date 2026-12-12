/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.ComposableArrows.One
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.Exact

meta import Mathlib.Tactic.FinCases

/-!
# Vertex-supported arrow diagrams

The source vertex `(A → 0)`, target vertex `(0 → B)` and diagonal `(B → B)`
are actual two-object diagrams. Evaluation at the source is left adjoint to
the source-vertex functor, and evaluation at the target is left adjoint to
the diagonal functor. The target vertex, diagonal and source vertex form a
natural short exact sequence, with its actual inclusion and projection.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups and their computation by resolutions
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComposableArrows
open scoped ZeroObject

universe u v

namespace CategoryTheory.ArrowVertex

variable (C : Type u) [Category.{v} C] [Abelian C]

abbrev Diagrams := ComposableArrows C 1

/-- The diagram supported at the source vertex. -/
def source : C ⥤ Diagrams C where
  obj A := ComposableArrows.mk₁ (0 : A ⟶ 0)
  map f := ComposableArrows.homMk₁ f 0 (by simp)
  map_id A := by
    apply ComposableArrows.hom_ext₁ <;> simp
  map_comp f g := by
    apply ComposableArrows.hom_ext₁ <;> simp

/-- The diagram supported at the target vertex. -/
def target : C ⥤ Diagrams C where
  obj B := ComposableArrows.mk₁ (0 : 0 ⟶ B)
  map f := ComposableArrows.homMk₁ 0 f (by simp)
  map_id B := by
    apply ComposableArrows.hom_ext₁ <;> simp
  map_comp f g := by
    apply ComposableArrows.hom_ext₁ <;> simp

/-- The identity arrow, represented by the constant two-vertex diagram. -/
abbrev diagonal : C ⥤ Diagrams C := Functor.const (Fin 2)

abbrev evalSource : Diagrams C ⥤ C := (evaluation (Fin 2) C).obj 0
abbrev evalTarget : Diagrams C ⥤ C := (evaluation (Fin 2) C).obj 1

instance : (source C).Additive where
  map_add {X Y f g} := by
    apply ComposableArrows.hom_ext₁
    · change f + g = f + g
      rfl
    · change (0 : (0 : C) ⟶ (0 : C)) = 0 + 0
      simp only [zero_add]

instance : (target C).Additive where
  map_add {X Y f g} := by
    apply ComposableArrows.hom_ext₁
    · change (0 : (0 : C) ⟶ (0 : C)) = 0 + 0
      simp only [zero_add]
    · change f + g = f + g
      rfl

/-- Evaluation at the source is left adjoint to the source-vertex diagram. -/
def evalSourceAdjunction : evalSource C ⊣ source C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A B =>
        { toFun := fun f => ComposableArrows.homMk₁ f 0 (by
            change A.map' 0 1 ≫ (0 : A.obj' 1 ⟶ 0) = f ≫ (0 : B ⟶ 0)
            simp)
          invFun := fun f => f.app 0
          left_inv := by intro f; rfl
          right_inv := by
            intro f
            apply ComposableArrows.hom_ext₁
            · rfl
            · change (0 : A.obj' 1 ⟶ 0) = f.app 1
              exact (Limits.isZero_zero C).eq_of_tgt _ _ }
      homEquiv_naturality_left_symm := by
        intro A A' B f g
        rfl
      homEquiv_naturality_right := by
        intro A B B' f g
        apply ComposableArrows.hom_ext₁
        · rfl
        · exact (Limits.isZero_zero C).eq_of_tgt _ _ }

/-- Evaluation at the target is left adjoint to the diagonal diagram. -/
def evalTargetAdjunction : evalTarget C ⊣ diagonal C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A B =>
        { toFun := fun f => ComposableArrows.homMk₁ (A.map' 0 1 ≫ f) f (by simp)
          invFun := fun f => f.app 1
          left_inv := by intro f; rfl
          right_inv := by
            intro f
            apply ComposableArrows.hom_ext₁
            · change A.map' 0 1 ≫ f.app 1 = f.app 0
              have h := f.naturality (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
              change A.map' 0 1 ≫ f.app 1 = f.app 0 ≫ 𝟙 B at h
              exact h.trans (Category.comp_id _)
            · rfl }
      homEquiv_naturality_left_symm := by
        intro A A' B f g
        rfl
      homEquiv_naturality_right := by
        intro A B B' f g
        apply ComposableArrows.hom_ext₁
        · exact (Category.assoc _ _ _).symm
        · rfl }

instance : (source C).IsRightAdjoint := ⟨evalSource C, ⟨evalSourceAdjunction C⟩⟩
instance : (diagonal C).IsRightAdjoint := ⟨evalTarget C, ⟨evalTargetAdjunction C⟩⟩

private abbrev zeroFunctor : C ⥤ C := (Functor.const C).obj (0 : C)

universe w w'

private instance : PreservesColimitsOfSize.{w', w} (zeroFunctor C) where
  preservesColimitsOfShape := fun {_} _ =>
    { preservesColimit := fun {_} =>
        { preserves := fun {_} _ =>
            ⟨{ desc := fun _ => 0
               fac := fun _ _ => (Limits.isZero_zero C).eq_of_src _ _
               uniq := fun _ _ _ => (Limits.isZero_zero C).eq_of_src _ _ }⟩ } }

private def sourceEvalSourceIso : source C ⋙ evalSource C ≅ 𝟭 C :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    change f ≫ 𝟙 B = 𝟙 A ≫ f
    simp)

private def sourceEvalTargetIso : source C ⋙ evalTarget C ≅ zeroFunctor C :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    change (0 : (0 : C) ⟶ 0) ≫ 𝟙 (0 : C) = 𝟙 (0 : C) ≫ 𝟙 (0 : C)
    exact (Limits.isZero_zero C).eq_of_src _ _)

instance source_preservesColimits : PreservesColimitsOfSize.{w', w} (source C) := by
  apply preservesColimits_of_evaluation
  intro i
  fin_cases i
  · exact preservesColimits_of_natIso (sourceEvalSourceIso C).symm
  · exact preservesColimits_of_natIso (sourceEvalTargetIso C).symm

/-- The target-vertex inclusion into the identity diagram. -/
def inclusion : target C ⟶ diagonal C where
  app B := ComposableArrows.homMk₁ 0 (𝟙 B) (by
    change (0 : (0 : C) ⟶ B) ≫ 𝟙 B = 0 ≫ 𝟙 B
    rfl)
  naturality {A B} f := by
    apply ComposableArrows.hom_ext₁
    · change (0 : (0 : C) ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ B) =
        (0 : (0 : C) ⟶ A) ≫ f
      simp only [zero_comp]
    · change f ≫ 𝟙 B = 𝟙 A ≫ f
      simp only [Category.comp_id, Category.id_comp]

/-- The identity diagram projects to the source vertex. -/
def projection : diagonal C ⟶ source C where
  app B := ComposableArrows.homMk₁ (𝟙 B) 0 (by
    change 𝟙 B ≫ (0 : B ⟶ (0 : C)) = 𝟙 B ≫ 0
    rfl)
  naturality {A B} f := by
    apply ComposableArrows.hom_ext₁
    · change f ≫ 𝟙 B = 𝟙 A ≫ f
      simp only [Category.comp_id, Category.id_comp]
    · change f ≫ (0 : B ⟶ (0 : C)) =
        (0 : A ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ (0 : C))
      simp only [comp_zero, zero_comp]

@[reassoc]
theorem inclusion_projection (B : C) :
    (inclusion C).app B ≫ (projection C).app B = 0 := by
  apply ComposableArrows.hom_ext₁
  · change (0 : (0 : C) ⟶ B) ≫ 𝟙 B = 0
    exact Category.comp_id _
  · change 𝟙 B ≫ (0 : B ⟶ (0 : C)) = 0
    exact Category.id_comp _

/-- The actual vertex-to-diagonal-to-vertex short complex. -/
def sequence (B : C) : ShortComplex (Diagrams C) :=
  ShortComplex.mk ((inclusion C).app B) ((projection C).app B)
    (inclusion_projection C B)

private theorem sourceComponent_eq_zero {B : C} {X : Diagrams C}
    (f : X ⟶ (diagonal C).obj B)
    (hf : f ≫ (projection C).app B = 0) : f.app 0 = 0 := by
  have h := NatTrans.congr_app hf 0
  change f.app 0 ≫ 𝟙 B = 0 at h
  exact (Category.comp_id _).symm.trans h

/-- The actual lift of a map annihilated by the vertex projection to its kernel vertex. -/
def kernelLift {B : C} {X : Diagrams C}
    (f : X ⟶ (diagonal C).obj B)
    (hf : f ≫ (projection C).app B = 0) : X ⟶ (target C).obj B :=
  ComposableArrows.homMk₁ (F := X) (G := (target C).obj B) 0 (f.app 1) (by
    change X.map' 0 1 ≫ f.app 1 = 0
    have h := f.naturality (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    change X.map' 0 1 ≫ f.app 1 = f.app 0 ≫ 𝟙 B at h
    simpa only [Category.comp_id, sourceComponent_eq_zero C f hf,
      zero_comp] using h)

/-- The vertex-kernel lift factors the original map through the actual inclusion. -/
theorem kernelLift_fac {B : C} {X : Diagrams C}
    (f : X ⟶ (diagonal C).obj B)
    (hf : f ≫ (projection C).app B = 0) :
    kernelLift C f hf ≫ (inclusion C).app B = f := by
  apply ComposableArrows.hom_ext₁
  · change (0 : X.obj' 0 ⟶ 0) ≫ (0 : 0 ⟶ B) = f.app 0
    rw [zero_comp, sourceComponent_eq_zero C f hf]
  · change f.app 1 ≫ 𝟙 B = f.app 1
    exact Category.comp_id _

/-- The actual vertex-kernel lift is unique among maps with the same inclusion composite. -/
theorem kernelLift_unique {B : C} {X : Diagrams C}
    (f : X ⟶ (diagonal C).obj B)
    (hf : f ≫ (projection C).app B = 0)
    (g : X ⟶ (target C).obj B) (hg : g ≫ (inclusion C).app B = f) :
    g = kernelLift C f hf := by
  apply ComposableArrows.hom_ext₁
  · exact (Limits.isZero_zero C).eq_of_tgt _ _
  · change g.app 1 = f.app 1
    have h := NatTrans.congr_app hg 1
    change g.app 1 ≫ 𝟙 B = f.app 1 at h
    simpa only [Category.comp_id] using h

/-- The target vertex is the actual kernel of the diagonal projection. -/
def sequenceKernel (B : C) :
    IsLimit (KernelFork.ofι ((inclusion C).app B) (inclusion_projection C B)) :=
  KernelFork.IsLimit.ofι _ _ (kernelLift C) (kernelLift_fac C) (kernelLift_unique C)

/-- The vertex sequence is short exact; it need not split as a diagram. -/
theorem sequence_shortExact (B : C) : (sequence C B).ShortExact where
  exact := (sequence C B).exact_of_f_is_kernel (sequenceKernel C B)
  mono_f := mono_of_isLimit_fork (sequenceKernel C B)
  epi_g := by
    haveI : ∀ i : Fin 2, Epi ((sequence C B).g.app i) := by
      intro i
      fin_cases i
      · change Epi (𝟙 B)
        infer_instance
      · change Epi (0 : B ⟶ 0)
        infer_instance
    exact NatTrans.epi_of_epi_app _

/-- The actual coefficient map between the two vertex sequences. -/
def sequenceMap {B B' : C} (f : B ⟶ B') : sequence C B ⟶ sequence C B' where
  τ₁ := (target C).map f
  τ₂ := (diagonal C).map f
  τ₃ := (source C).map f
  comm₁₂ := (inclusion C).naturality f
  comm₂₃ := (projection C).naturality f

end CategoryTheory.ArrowVertex
