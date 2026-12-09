/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.YonedaDeltaFunctor

/-!
# The native covariant Ext δ-functor

For a fixed source object, native Ext is a cohomological δ-functor on the
coefficient category. Its boundary is literal postcomposition with the
class of the actual short exact sequence. This is the native covariant
boundary convention, with no additional contravariant sign.

Actual source maps induce morphisms of these δ-functors contravariantly.
Every exactness field comes from the native covariant Ext sequence.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The actual covariant boundary on the category of short exact sequences. -/
def covariantConnecting (X : C) (n : ℕ) :
    (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃ ⋙ extFunctorObj X n ⟶
      (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₁ ⋙ extFunctorObj X (n + 1) where
  app S := AddCommGrpCat.ofHom (S.property.extClass.postcomp X rfl)
  naturality {S T} f := by
    ext x
    change (x.comp (Ext.mk₀ f.hom.τ₃) (add_zero n)).comp T.property.extClass rfl =
      (x.comp S.property.extClass rfl).comp (Ext.mk₀ f.hom.τ₁) (add_zero (n + 1))
    calc
      _ = x.comp ((Ext.mk₀ f.hom.τ₃).comp T.property.extClass (zero_add 1)) rfl :=
        Ext.comp_assoc_of_second_deg_zero _ _ _ rfl
      _ = x.comp (S.property.extClass.comp (Ext.mk₀ f.hom.τ₁) (add_zero 1)) rfl := by
        rw [← ShortComplex.ShortExact.extClass_naturality S.property T.property f.hom]
      _ = _ := (Ext.comp_assoc_of_third_deg_zero _ _ _ rfl).symm

/-- The covariant boundary is the actual native Yoneda product. -/
@[simp]
theorem covariantConnecting_apply (X : C) (n : ℕ) (S : ShortComplex.ShortExactSequences C)
    (x : Ext X S.obj.X₃ n) :
    ((covariantConnecting X n).app S).hom x = x.comp S.property.extClass rfl := rfl

/-- Native Ext exactness defines its full covariant cohomological δ-functor. -/
def covariantDeltaFunctor (X : C) : CohomologicalDeltaFunctor C AddCommGrpCat.{w} where
  T := extFunctorObj X
  additive n := by infer_instance
  connecting := covariantConnecting X
  exactLeft n S := by
    refine ⟨?_, ?_⟩
    · ext x
      change (x.comp S.property.extClass rfl).comp (Ext.mk₀ S.obj.f) (add_zero (n + 1)) = 0
      rw [Ext.comp_assoc_of_third_deg_zero, S.property.extClass_comp, Ext.comp_zero]
    · exact Ext.covariant_sequence_exact₁' X S.property n (n + 1) rfl
  exactMiddle n S := by
    refine ⟨?_, ?_⟩
    · ext x
      change (x.comp (Ext.mk₀ S.obj.f) (add_zero n)).comp (Ext.mk₀ S.obj.g) (add_zero n) = 0
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ShortComplex.zero,
        Ext.mk₀_zero, Ext.comp_zero]
    · exact Ext.covariant_sequence_exact₂' X S.property n
  exactRight n S := by
    refine ⟨?_, ?_⟩
    · ext x
      change (x.comp (Ext.mk₀ S.obj.g) (add_zero n)).comp S.property.extClass rfl = 0
      rw [Ext.comp_assoc_of_second_deg_zero, S.property.comp_extClass, Ext.comp_zero]
    · exact Ext.covariant_sequence_exact₃' X S.property n (n + 1) rfl
  monoZero S := by
    letI : Mono S.obj.f := S.property.mono_f
    change Mono (AddCommGrpCat.ofHom ((Ext.mk₀ S.obj.f).postcomp X (add_zero 0)))
    exact Ext.mono_postcomp_mk₀_of_mono X S.obj.f

/-- Each degree is the original native coefficient Ext functor. -/
@[simp]
theorem covariantDeltaFunctor_T (X : C) (n : ℕ) :
    (covariantDeltaFunctor X).T n = extFunctorObj X n := rfl

/-- An actual source morphism induces a contravariant morphism of the native Ext δ-functors. -/
def covariantDeltaFunctorMap {X X' : C} (f : X ⟶ X') :
    covariantDeltaFunctor X' ⟶ covariantDeltaFunctor X :=
  CohomologicalDeltaFunctor.homMk
    (fun n => (extFunctor (C := C) n).map f.op)
    (fun n S => by
      ext x
      change (Ext.mk₀ f).comp (x.comp S.property.extClass rfl) (zero_add (n + 1)) =
        ((Ext.mk₀ f).comp x (zero_add n)).comp S.property.extClass rfl
      exact (Ext.comp_assoc _ _ _ (zero_add n) rfl (by simp)).symm)

/-- The induced degree map is the actual native source precomposition. -/
@[simp]
theorem covariantDeltaFunctorMap_app {X X' : C} (f : X ⟶ X') (n : ℕ) :
    CohomologicalDeltaFunctor.Hom.app (covariantDeltaFunctorMap f) n =
      (extFunctor (C := C) n).map f.op := rfl

/-- Identity source maps give identity δ-functor morphisms. -/
@[simp]
theorem covariantDeltaFunctorMap_id (X : C) : covariantDeltaFunctorMap (𝟙 X) = 𝟙 _ := by
  apply CohomologicalDeltaFunctor.hom_ext
  intro n
  simp only [covariantDeltaFunctorMap_app, CohomologicalDeltaFunctor.Hom.id_app,
    op_id, Functor.map_id]

/-- Actual source composition is retained in its contravariant order. -/
@[simp]
theorem covariantDeltaFunctorMap_comp {X X' X'' : C} (f : X ⟶ X') (f' : X' ⟶ X'') :
    covariantDeltaFunctorMap (f ≫ f') =
      covariantDeltaFunctorMap f' ≫ covariantDeltaFunctorMap f := by
  apply CohomologicalDeltaFunctor.hom_ext
  intro n
  simp only [covariantDeltaFunctorMap_app, CohomologicalDeltaFunctor.Hom.comp_app,
    op_comp, Functor.map_comp]

end CategoryTheory.Abelian.Ext
