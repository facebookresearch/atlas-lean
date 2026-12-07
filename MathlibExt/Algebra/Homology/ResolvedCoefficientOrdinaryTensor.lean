/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolvedCoefficientTensor
public import MathlibExt.Algebra.Homology.TotalComplexSingle
public import Mathlib.Algebra.Homology.Additive

/-!
# Ordinary tensor coordinates for resolved coefficients

The native tensor total of `K` and `M[0]` is canonically the complex with
terms `M ⊗ Kₙ`. The comparison uses the native single-complex comparison,
totalization, and tensor commutor. Its naturality identifies the coefficient
augmentation with the actual maps of both tensor factors. No exactness of the
coefficient tensor functor is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w

namespace ModuleCat.ResolvedCoefficientTensor

variable (R : Type u) [CommRing R]

local notation "C" => ModuleCat.{max u w} R
local notation "D" => ModuleCat.{v} R
local notation "E" => ModuleCat.{max u v w} R
local notation "c" => ComplexShape.down ℕ
local notation "F" => ModuleCat.tensorBifunctorAt.{u, v, max u w} R

local instance (K : ChainComplex D ℕ) (P : ChainComplex C ℕ) :
    HomologicalComplex.HasMapBifunctor K P F c :=
  HomologicalComplex₂.hasTotalDownNat _

/-- Exchange the two ordinary coefficient tensor factors using the native
linear tensor commutor, naturally in the complex term. -/
def ordinaryCoefficientSwap (M : C) :
    F.flip.obj M ≅ (ModuleCat.tensorBifunctorAt.{u, max u w, v} R).obj M :=
  NatIso.ofComponents (fun X => (TensorProduct.comm R X M).toModuleIso) (by
    intro X Y f
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x m
    change TensorProduct.comm R Y M
        (TensorProduct.map f.hom (LinearMap.id : M →ₗ[R] M) (x ⊗ₜ[R] m)) =
      TensorProduct.map (LinearMap.id : M →ₗ[R] M) f.hom
        (TensorProduct.comm R X M (x ⊗ₜ[R] m))
    simp only [TensorProduct.map_tmul, TensorProduct.comm_tmul, LinearMap.id_apply])

/-- Apply the native single-complex comparison in every outer degree. -/
private def ordinaryCoefficientBicomplexIso (K : ChainComplex D ℕ) (M : C) :
    ((F.mapBifunctorHomologicalComplex c c).obj K).obj
        ((ChainComplex.single₀ C).obj M) ≅
      ((ChainComplex.single₀ E).mapHomologicalComplex c).obj
        (((F.flip.obj M).mapHomologicalComplex c).obj K) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (HomologicalComplex.singleMapHomologicalComplex (F.obj (K.X i)) c 0).app M)
    (by
      intro i j hij
      change (HomologicalComplex.singleMapHomologicalComplex (F.obj (K.X i)) c 0).hom.app M ≫
          (ChainComplex.single₀ E).map ((F.map (K.d i j)).app M) =
        ((F.map (K.d i j)).mapHomologicalComplex c).app
            ((ChainComplex.single₀ C).obj M) ≫
          (HomologicalComplex.singleMapHomologicalComplex (F.obj (K.X j)) c 0).hom.app M
      rw [HomologicalComplex.natTransMapHomologicalComplex_app_single_obj]
      simp only [Category.assoc, Iso.inv_hom_id_assoc])

/-- The actual ordinary tensor-total comparison. Its last factor is the
native tensor commutor, so the output coefficient appears on the left. -/
def ordinaryCoefficientTensorIso (K : ChainComplex D ℕ) (M : C) :
    ordinaryModel R K M ≅
      (((ModuleCat.tensorBifunctorAt.{u, max u w, v} R).obj M).mapHomologicalComplex c).obj K :=
  HomologicalComplex₂.total.mapIso (ordinaryCoefficientBicomplexIso R K M) c ≪≫
    HomologicalComplex₂.single₀MapTotalIso
      (((F.flip.obj M).mapHomologicalComplex c).obj K) ≪≫
    ((ordinaryCoefficientSwap R M).mapHomologicalComplex c).app K

/-- The degree `(n,0)` tensor-total coprojection for ordinary coefficients. -/
def ordinaryCoefficientι (K : ChainComplex D ℕ) (M : C) (n : ℕ) :
    ModuleCat.tensorObjAt R (K.X n) M ⟶ (ordinaryModel R K M).X n :=
  HomologicalComplex.ιMapBifunctor K ((ChainComplex.single₀ C).obj M) F c n 0 n
    (Nat.add_zero n)

/-- The sole supported coefficient row retains the native commutor on each
actual tensor word. -/
@[reassoc]
theorem ordinaryCoefficientι_tensorIso (K : ChainComplex D ℕ) (M : C) (n : ℕ) :
    ordinaryCoefficientι R K M n ≫ (ordinaryCoefficientTensorIso R K M).hom.f n =
      (TensorProduct.comm R (K.X n) M).toModuleIso.hom := by
  have hrow : ((ordinaryCoefficientBicomplexIso R K M).hom.f n).f 0 = 𝟙 _ := by
    simp only [ordinaryCoefficientBicomplexIso,
      HomologicalComplex.Hom.isoOfComponents_hom_f,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
    rfl
  dsimp only [ordinaryCoefficientTensorIso, Iso.trans_hom, HomologicalComplex.comp_f,
    HomologicalComplex₂.total.mapIso, ordinaryCoefficientι,
    HomologicalComplex.ιMapBifunctor]
  rw [HomologicalComplex₂.ιTotal_map_assoc, hrow, Category.id_comp,
    HomologicalComplex₂.ιTotal_comp_single₀MapTotalIso_hom_assoc, Category.id_comp]
  rfl

/-- The comparison reads a native `(n,0)` coprojection as `m ⊗ x`. -/
theorem ordinaryCoefficientTensorIso_tmul (K : ChainComplex D ℕ) (M : C)
    (n : ℕ) (x : K.X n) (m : M) :
    ((ordinaryCoefficientTensorIso R K M).hom.f n).hom
        ((ordinaryCoefficientι R K M n).hom (x ⊗ₜ[R] m)) = m ⊗ₜ[R] x := by
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (ordinaryCoefficientι_tensorIso R K M n)) (x ⊗ₜ[R] m)

/-- The ordinary coefficient tensor map is the actual uncurried tensor map,
packaged with the native complex differential. -/
def ordinaryTermwiseBaseChange {K L : ChainComplex D ℕ}
    (a : K ⟶ L) {M N : C} (f : M ⟶ N) :
    (((ModuleCat.tensorBifunctorAt.{u, max u w, v} R).obj M).mapHomologicalComplex c).obj K ⟶
      (((ModuleCat.tensorBifunctorAt.{u, max u w, v} R).obj N).mapHomologicalComplex c).obj L :=
  (((ModuleCat.tensorBifunctorAt.{u, max u w, v} R).map f).mapHomologicalComplex c).app K ≫
    (((ModuleCat.tensorBifunctorAt.{u, max u w, v} R).obj N).mapHomologicalComplex c).map a

/-- The ordinary tensor map changes the actual coefficient and complex
factors before applying the native commutor. -/
@[reassoc]
theorem ordinaryCoefficientTensorIso_baseChange {K L : ChainComplex D ℕ}
    (a : K ⟶ L) {M N : C} (f : M ⟶ N) :
    ordinaryBaseChange R a f ≫ (ordinaryCoefficientTensorIso R L N).hom =
      (ordinaryCoefficientTensorIso R K M).hom ≫
        ordinaryTermwiseBaseChange R a f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex₂.total.hom_ext
  intro i j hij
  cases j with
  | zero =>
      have hi : i = n := hij
      subst i
      change ordinaryCoefficientι R K M n ≫
          (ordinaryBaseChange R a f ≫ (ordinaryCoefficientTensorIso R L N).hom).f n = _
      dsimp only [ordinaryBaseChange, complexFunctor,
        CategoryTheory.Functor.map₂HomologicalComplex, HomologicalComplex.comp_f]
      rw [HomologicalComplex.ι_mapBifunctorMap_assoc,
        HomologicalComplex.ι_mapBifunctorMap_assoc,
        ordinaryCoefficientι_tensorIso]
      rw [← Category.assoc, ordinaryCoefficientι_tensorIso]
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x m
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.tensorHomAt_tmul, HomologicalComplex.id_f,
        ChainComplex.single₀_map_f_zero]
      rfl
  | succ j =>
      exact ((F.obj (K.X i)).map_isZero
        (HomologicalComplex.isZero_single_obj_X c 0 M (j + 1)
          (Nat.succ_ne_zero j))).eq_of_src _ _

/-- Resolving the coefficient and then applying the tensor coordinate
comparison retains the actual maps of both factors. -/
@[reassoc]
theorem augmentation_termwise_baseChange {K L : ChainComplex D ℕ}
    (a : K ⟶ L) {M N : C} (f : M ⟶ N) :
    simultaneousChainMap R a f ≫ augmentation R L N ≫
        (ordinaryCoefficientTensorIso R L N).hom =
      augmentation R K M ≫ (ordinaryCoefficientTensorIso R K M).hom ≫
        ordinaryTermwiseBaseChange R a f := by
  rw [← Category.assoc, augmentation_baseChange, Category.assoc]
  rw [ordinaryCoefficientTensorIso_baseChange]

end ModuleCat.ResolvedCoefficientTensor
