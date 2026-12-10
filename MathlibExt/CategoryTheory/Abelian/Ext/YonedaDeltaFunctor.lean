/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.Category
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# The contravariant Ext δ-functor with Yoneda boundaries

For a fixed coefficient object, native Ext is a cohomological δ-functor on
the opposite abelian category. Its boundary is literal precomposition with
the native class of the original short exact sequence. Native Ext exact
sequences supply all exactness axioms.

This is the Yoneda boundary convention. The standard contravariant boundary
`Ext.δ` is the same precomposition multiplied by `(-1)^(n+1)`; both maps are
retained explicitly rather than identifying their signs in general.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- Native Ext with fixed coefficient object, retaining its contravariant source map. -/
abbrev contravariantFunctor (Y : C) (n : ℕ) : Cᵒᵖ ⥤ AddCommGrpCat.{w} :=
  (extFunctor (C := C) n).flip.obj Y

/-- The native source map is literal precomposition by the degree-zero morphism. -/
@[simp]
theorem contravariantFunctor_map (Y : C) (n : ℕ) {X X' : Cᵒᵖ} (f : X ⟶ X') :
    (contravariantFunctor Y n).map f =
      AddCommGrpCat.ofHom ((Ext.mk₀ f.unop).precomp Y (zero_add n)) := rfl

/-- The actual Yoneda boundary on the opposite category of short exact sequences. -/
def yonedaConnecting (Y : C) (n : ℕ) :
    (ShortComplex.isShortExact Cᵒᵖ).ι ⋙ ShortComplex.π₃ ⋙ contravariantFunctor Y n ⟶
      (ShortComplex.isShortExact Cᵒᵖ).ι ⋙ ShortComplex.π₁ ⋙ contravariantFunctor Y (n + 1) where
  app S := AddCommGrpCat.ofHom ((S.property.unop).extClass.precomp Y (Nat.add_comm 1 n))
  naturality {S T} f := by
    ext x
    let hS := S.property.unop
    let hT := T.property.unop
    let φ := f.hom.unop
    change hT.extClass.comp ((Ext.mk₀ φ.τ₁).comp x (zero_add n)) (Nat.add_comm 1 n) =
      (Ext.mk₀ φ.τ₃).comp (hS.extClass.comp x (Nat.add_comm 1 n)) (zero_add (n + 1))
    calc
      _ = (hT.extClass.comp (Ext.mk₀ φ.τ₁) (add_zero 1)).comp x (Nat.add_comm 1 n) :=
        (Ext.comp_assoc_of_second_deg_zero hT.extClass (Ext.mk₀ φ.τ₁) x
          (Nat.add_comm 1 n)).symm
      _ = ((Ext.mk₀ φ.τ₃).comp hS.extClass (zero_add 1)).comp x (Nat.add_comm 1 n) := by
        rw [ShortComplex.ShortExact.extClass_naturality hT hS φ]
      _ = _ := Ext.comp_assoc (Ext.mk₀ φ.τ₃) hS.extClass x (zero_add 1)
        (Nat.add_comm 1 n) (by simpa only [zero_add] using Nat.add_comm 1 n)

/-- The boundary evaluates to the actual native short-exact extension class. -/
@[simp]
theorem yonedaConnecting_apply (Y : C) (n : ℕ) (S : ShortComplex.ShortExactSequences Cᵒᵖ)
    (x : Ext S.obj.X₃.unop Y n) :
    ((yonedaConnecting Y n).app S).hom x =
      (S.property.unop).extClass.comp x (Nat.add_comm 1 n) := rfl

/-- Native contravariant Ext exactness defines the full Yoneda δ-functor. -/
def yonedaDeltaFunctor (Y : C) : CohomologicalDeltaFunctor Cᵒᵖ AddCommGrpCat.{w} where
  T := contravariantFunctor Y
  additive n := by infer_instance
  connecting := yonedaConnecting Y
  exactLeft n S := by
    let hS := S.property.unop
    refine ⟨?_, ?_⟩
    · ext x
      change (Ext.mk₀ S.obj.unop.g).comp
        (hS.extClass.comp x (Nat.add_comm 1 n)) (zero_add (n + 1)) = 0
      exact hS.comp_extClass_assoc x (Nat.add_comm 1 n)
    · exact Ext.contravariant_sequence_exact₃' hS Y n (n + 1) (Nat.add_comm 1 n)
  exactMiddle n S := by
    refine ⟨?_, ?_⟩
    · ext x
      change (Ext.mk₀ S.obj.unop.f).comp
        ((Ext.mk₀ S.obj.unop.g).comp x (zero_add n)) (zero_add n) = 0
      rw [Ext.mk₀_comp_mk₀_assoc, ShortComplex.zero, Ext.mk₀_zero, Ext.zero_comp]
    · exact Ext.contravariant_sequence_exact₂' S.property.unop Y n
  exactRight n S := by
    let hS := S.property.unop
    refine ⟨?_, ?_⟩
    · ext x
      change hS.extClass.comp
        ((Ext.mk₀ S.obj.unop.f).comp x (zero_add n)) (Nat.add_comm 1 n) = 0
      exact hS.extClass_comp_assoc x
    · exact Ext.contravariant_sequence_exact₁' hS Y n (n + 1) (Nat.add_comm 1 n)
  monoZero S := by
    letI : Epi S.obj.unop.g := S.property.unop.epi_g
    change Mono (AddCommGrpCat.ofHom ((Ext.mk₀ S.obj.unop.g).precomp Y (zero_add 0)))
    exact Ext.mono_precomp_mk₀_of_epi Y S.obj.unop.g

/-- Each degree is the original native contravariant Ext functor. -/
@[simp]
theorem yonedaDeltaFunctor_T (Y : C) (n : ℕ) :
    (yonedaDeltaFunctor Y).T n = contravariantFunctor Y n := rfl

/-- The standard native contravariant boundary retains its prescribed sign. -/
theorem standardBoundary_eq_signed_yoneda {S : ShortComplex C} (hS : S.ShortExact)
    (Y : C) (n : ℕ) (x : Ext S.X₁ Y n) :
    Ext.δ hS n (n + 1) rfl x =
      Int.negOnePow (n + 1) • hS.extClass.comp x (Nat.add_comm 1 n) := rfl

/-- An actual coefficient map induces a morphism of the native Yoneda δ-functors. -/
def yonedaDeltaFunctorMap {Y Y' : C} (g : Y ⟶ Y') :
    yonedaDeltaFunctor Y ⟶ yonedaDeltaFunctor Y' :=
  CohomologicalDeltaFunctor.homMk
    (fun n => (extFunctor (C := C) n).flip.map g)
    (fun n S => by
      ext x
      change ((S.property.unop).extClass.comp x (Nat.add_comm 1 n)).comp
          (Ext.mk₀ g) (add_zero (n + 1)) =
        (S.property.unop).extClass.comp (x.comp (Ext.mk₀ g) (add_zero n)) (Nat.add_comm 1 n)
      exact Ext.comp_assoc_of_third_deg_zero _ _ _ _)

/-- The induced degree map is the actual native coefficient postcomposition. -/
@[simp]
theorem yonedaDeltaFunctorMap_app {Y Y' : C} (g : Y ⟶ Y') (n : ℕ) :
    CohomologicalDeltaFunctor.Hom.app (yonedaDeltaFunctorMap g) n =
      (extFunctor (C := C) n).flip.map g := rfl

/-- Identity coefficient maps give identity morphisms of δ-functors. -/
@[simp]
theorem yonedaDeltaFunctorMap_id (Y : C) : yonedaDeltaFunctorMap (𝟙 Y) = 𝟙 _ := by
  apply CohomologicalDeltaFunctor.hom_ext
  intro n
  simp only [yonedaDeltaFunctorMap_app, CohomologicalDeltaFunctor.Hom.id_app, Functor.map_id]

/-- Coefficient composition is retained by the full δ-functor map. -/
@[simp]
theorem yonedaDeltaFunctorMap_comp {Y Y' Y'' : C} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    yonedaDeltaFunctorMap (g ≫ g') = yonedaDeltaFunctorMap g ≫ yonedaDeltaFunctorMap g' := by
  apply CohomologicalDeltaFunctor.hom_ext
  intro n
  simp only [yonedaDeltaFunctorMap_app, CohomologicalDeltaFunctor.Hom.comp_app, Functor.map_comp]

/-- Native coefficient Ext data is functorial as a full cohomological δ-functor. -/
def yonedaDeltaFunctorFamily : C ⥤ CohomologicalDeltaFunctor Cᵒᵖ AddCommGrpCat.{w} where
  obj := yonedaDeltaFunctor
  map := yonedaDeltaFunctorMap
  map_id := yonedaDeltaFunctorMap_id
  map_comp := yonedaDeltaFunctorMap_comp

end CategoryTheory.Abelian.Ext
