/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Tensor

/-!
# Functoriality of mixed tensor products

Tensor maps use the original native tensor chain map. Its compatibility
with the mixed operators follows from the two original mixed-map squares
on tensor summands. The second-variable functor is additive.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Category CategoryTheory.Preadditive HomologicalComplex

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasZeroObject C] [(curriedTensor C).Additive]
  [∀ X : C, ((curriedTensor C).obj X).Additive]

section NativeMap

variable {K K' L L' : ChainComplex C ℕ}
  [HomologicalComplex.HasTensor K L] [HomologicalComplex.HasTensor K' L']

/-- The native tensor chain map on every original summand. -/
@[reassoc]
theorem nativeTensorHom_ι (f : K ⟶ K') (g : L ⟶ L') (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj K L p q n h ≫ (HomologicalComplex.tensorHom f g).f n =
      (f.f p ⊗ₘ g.f q) ≫ HomologicalComplex.ιTensorObj K' L' p q n h := by
  simpa only [HomologicalComplex.tensorHom, tensorHom_def] using
    HomologicalComplex.ι_mapBifunctorMap f g (curriedTensor C) (ComplexShape.down ℕ) p q n h

end NativeMap

section Interchange

variable {X X' Y Y' Z Z' : C}

/-- A commuting square in the first variable remains a commuting square
after tensoring with any morphism in the second variable. -/
@[reassoc]
theorem tensorHom_comm_left (f : X ⟶ X') (f' : Y ⟶ Y') (g : Z ⟶ Z')
    (a : X ⟶ Y) (a' : X' ⟶ Y') (h : f ≫ a' = a ≫ f') :
    (f ⊗ₘ g) ≫ (a' ▷ Z') = (a ▷ Z) ≫ (f' ⊗ₘ g) := by
  calc
    (f ⊗ₘ g) ≫ (a' ▷ Z') = (f ≫ a') ⊗ₘ g := by
      rw [← CategoryTheory.MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, comp_id]
    _ = (a ≫ f') ⊗ₘ g := by rw [h]
    _ = (a ▷ Z) ≫ (f' ⊗ₘ g) := by
      rw [← CategoryTheory.MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, id_comp]

/-- A commuting square in the second variable remains a commuting square
after tensoring with any morphism in the first variable. -/
@[reassoc]
theorem tensorHom_comm_right (f : X ⟶ X') (g : Y ⟶ Y') (g' : Z ⟶ Z')
    (a : Y ⟶ Z) (a' : Y' ⟶ Z') (h : g ≫ a' = a ≫ g') :
    (f ⊗ₘ g) ≫ (X' ◁ a') = (X ◁ a) ≫ (f ⊗ₘ g') := by
  calc
    (f ⊗ₘ g) ≫ (X' ◁ a') = f ⊗ₘ (g ≫ a') := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, comp_id]
    _ = f ⊗ₘ (a ≫ g') := by rw [h]
    _ = (X ◁ a) ≫ (f ⊗ₘ g') := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, id_comp]

end Interchange

section Maps

variable {M M' N N' : MixedComplex C}
  [HomologicalComplex.HasTensor M.underlying N.underlying]
  [HomologicalComplex.HasTensor M'.underlying N'.underlying]

/-- Compatibility of the native tensor map with the actual mixed operator. -/
theorem nativeTensorHom_comm_B (f : M ⟶ M') (g : N ⟶ N') (n : ℕ) :
    (HomologicalComplex.tensorHom f.underlying g.underlying).f n ≫ (tensorObj M' N').B n =
      (tensorObj M N).B n ≫ (HomologicalComplex.tensorHom f.underlying g.underlying).f (n + 1) := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  rw [nativeTensorHom_ι_assoc, tensorObj_B_ι, tensorObj_B_ι_assoc]
  simp only [comp_add, add_comp, Linear.comp_units_smul, Linear.units_smul_comp,
    assoc, nativeTensorHom_ι]
  congr 1
  · rw [← tensorHom_comm_left_assoc (f.underlying.f p) (f.underlying.f (p + 1))
      (g.underlying.f q) (M.B p) (M'.B p) (f.comm_B p)]
  · rw [← tensorHom_comm_right_assoc (f.underlying.f p) (g.underlying.f q)
      (g.underlying.f (q + 1)) (N.B q) (N'.B q) (g.comm_B q)]

/-- Tensor product of mixed-complex morphisms. -/
def tensorHom (f : M ⟶ M') (g : N ⟶ N') : tensorObj M N ⟶ tensorObj M' N' where
  underlying := HomologicalComplex.tensorHom f.underlying g.underlying
  comm_B' := nativeTensorHom_comm_B f g

@[simp] theorem tensorHom_underlying (f : M ⟶ M') (g : N ⟶ N') :
    (tensorHom f g).underlying = HomologicalComplex.tensorHom f.underlying g.underlying := rfl

/-- The mixed tensor map is characterized on native tensor summands. -/
@[reassoc]
theorem tensorHom_ι (f : M ⟶ M') (g : N ⟶ N') (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj M.underlying N.underlying p q n h ≫
        (tensorHom f g).underlying.f n =
      (f.underlying.f p ⊗ₘ g.underlying.f q) ≫
        HomologicalComplex.ιTensorObj M'.underlying N'.underlying p q n h :=
  nativeTensorHom_ι f.underlying g.underlying p q n h

end Maps

@[simp] theorem tensorHom_id (M N : MixedComplex C)
    [HomologicalComplex.HasTensor M.underlying N.underlying] :
    tensorHom (𝟙 M) (𝟙 N) = 𝟙 (tensorObj M N) := by
  apply MixedComplex.hom_ext
  ext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp [tensorHom_underlying, nativeTensorHom_ι]

/-- Tensoring preserves composition in both variables simultaneously. -/
theorem tensorHom_comp {M₁ M₂ M₃ N₁ N₂ N₃ : MixedComplex C}
    [HomologicalComplex.HasTensor M₁.underlying N₁.underlying]
    [HomologicalComplex.HasTensor M₂.underlying N₂.underlying]
    [HomologicalComplex.HasTensor M₃.underlying N₃.underlying]
    (f₁ : M₁ ⟶ M₂) (f₂ : M₂ ⟶ M₃) (g₁ : N₁ ⟶ N₂) (g₂ : N₂ ⟶ N₃) :
    tensorHom (f₁ ≫ f₂) (g₁ ≫ g₂) = tensorHom f₁ g₁ ≫ tensorHom f₂ g₂ := by
  apply MixedComplex.hom_ext
  ext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [comp_underlying, tensorHom_underlying, HomologicalComplex.comp_f, assoc,
    nativeTensorHom_ι, nativeTensorHom_ι_assoc, tensorHom_comp_tensorHom]

section Bifunctor

variable [∀ K L : ChainComplex C ℕ, HomologicalComplex.HasTensor K L]

/-- The bifunctor of actual mixed tensor products. -/
def tensorFunctor : MixedComplex C ⥤ MixedComplex C ⥤ MixedComplex C where
  obj M :=
    { obj := tensorObj M
      map g := tensorHom (𝟙 M) g
      map_id N := tensorHom_id M N
      map_comp g₁ g₂ := by
        simpa only [id_comp] using tensorHom_comp (𝟙 M) (𝟙 M) g₁ g₂ }
  map f :=
    { app N := tensorHom f (𝟙 N)
      naturality g := by
        rw [← tensorHom_comp, ← tensorHom_comp]
        simp }
  map_id M := by ext N; exact tensorHom_id M N
  map_comp f₁ f₂ := by
    ext N
    simpa only [id_comp] using tensorHom_comp f₁ f₂ (𝟙 N) (𝟙 N)

@[simp] theorem tensorFunctor_obj_obj (M N : MixedComplex C) :
    ((tensorFunctor (C := C)).obj M).obj N = tensorObj M N := rfl

@[simp] theorem tensorFunctor_obj_map {M N N' : MixedComplex C} (g : N ⟶ N') :
    ((tensorFunctor (C := C)).obj M).map g = tensorHom (𝟙 M) g := rfl

@[simp] theorem tensorFunctor_map_app {M M' : MixedComplex C} (f : M ⟶ M') (N : MixedComplex C) :
    ((tensorFunctor (C := C)).map f).app N = tensorHom f (𝟙 N) := rfl

/-- Tensoring in the second variable is additive, inherited from the
original additive tensor functor on the ambient category. -/
instance tensorFunctor_obj_additive (M : MixedComplex C) :
    ((tensorFunctor (C := C)).obj M).Additive where
  map_add f g := by
    apply MixedComplex.hom_ext
    ext n
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    simp [tensorFunctor_obj_map, tensorHom_underlying, nativeTensorHom_ι,
      tensorHom_def, whiskerLeft_add, comp_add]

end Bifunctor

section ZeroOperator

/-- A native chain complex with the zero mixed operator. -/
def zeroB (K : ChainComplex C ℕ) : MixedComplex C where
  underlying := K
  B n := 0
  B_sq n := by simp
  B_b_zero := by simp
  anticomm n := by simp

@[simp] theorem zeroB_underlying (K : ChainComplex C ℕ) : (zeroB K).underlying = K := rfl

@[simp] theorem zeroB_B (K : ChainComplex C ℕ) (n : ℕ) : (zeroB K).B n = 0 := rfl

/-- Every original chain map is a mixed map between the zero-operator models. -/
def zeroBMap {K L : ChainComplex C ℕ} (f : K ⟶ L) : zeroB K ⟶ zeroB L where
  underlying := f
  comm_B' n := by simp

@[simp] theorem zeroBMap_underlying {K L : ChainComplex C ℕ} (f : K ⟶ L) :
    (zeroBMap f).underlying = f := rfl

/-- The canonical zero-operator functor retains all native complexes and maps. -/
def zeroBFunctor : ChainComplex C ℕ ⥤ MixedComplex C where
  obj := zeroB
  map := zeroBMap
  map_id K := by apply MixedComplex.hom_ext; rfl
  map_comp f g := by apply MixedComplex.hom_ext; rfl

@[simp] theorem zeroBFunctor_forget : zeroBFunctor (C := C) ⋙ underlyingFunctor C = 𝟭 _ := rfl

end ZeroOperator

section LiftIso

/-- Lift an original chain isomorphism after its forward mixed square has
been proved. The inverse mixed square is derived from that one square. -/
def isoOfUnderlying {M N : MixedComplex C} (e : M.underlying ≅ N.underlying)
    (h : ∀ n : ℕ, e.hom.f n ≫ N.B n = M.B n ≫ e.hom.f (n + 1)) : M ≅ N where
  hom := { underlying := e.hom, comm_B' := h }
  inv :=
    { underlying := e.inv
      comm_B' n := by
        have hl : e.inv.f n ≫ e.hom.f n = 𝟙 _ := by
          simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
            congrArg (fun f => f.f n) e.inv_hom_id
        have hr : e.hom.f (n + 1) ≫ e.inv.f (n + 1) = 𝟙 _ := by
          simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
            congrArg (fun f => f.f (n + 1)) e.hom_inv_id
        calc
          e.inv.f n ≫ M.B n =
              e.inv.f n ≫ M.B n ≫ (e.hom.f (n + 1) ≫ e.inv.f (n + 1)) := by rw [hr]; simp
          _ = e.inv.f n ≫ (e.hom.f n ≫ N.B n) ≫ e.inv.f (n + 1) := by rw [h]; simp [assoc]
          _ = N.B n ≫ e.inv.f (n + 1) := by rw [← assoc, hl]; simp }
  hom_inv_id := by apply MixedComplex.hom_ext; exact e.hom_inv_id
  inv_hom_id := by apply MixedComplex.hom_ext; exact e.inv_hom_id

@[simp] theorem isoOfUnderlying_hom_underlying {M N : MixedComplex C}
    (e : M.underlying ≅ N.underlying)
    (h : ∀ n : ℕ, e.hom.f n ≫ N.B n = M.B n ≫ e.hom.f (n + 1)) :
    (isoOfUnderlying e h).hom.underlying = e.hom := rfl

@[simp] theorem isoOfUnderlying_inv_underlying {M N : MixedComplex C}
    (e : M.underlying ≅ N.underlying)
    (h : ∀ n : ℕ, e.hom.f n ≫ N.B n = M.B n ≫ e.hom.f (n + 1)) :
    (isoOfUnderlying e h).inv.underlying = e.inv := rfl

end LiftIso

end MixedComplex
