/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.MapFunctor
public import MathlibExt.Algebra.Homology.MixedComplex.RescaleB
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesFunctoriality
public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor

/-!
# Coefficients in mixed complexes and SBI sequences

Tensoring with a module gives an additive functor on mixed complexes. Both coefficient maps
and mixed-complex maps act naturally, including on the Connes operator. The coefficient
modules, mixed-complex terms, and ring have independent universes.

The existing Connes construction gives the SBI sequence of the tensor complex for every
coefficient module. No identification of tensor products of homology with homology of tensor
products is used. The cycle formulas below describe the actual maps on these tensor complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace MixedComplex

variable (R : Type u) [CommRing R]

/-- Tensor a mixed complex with a coefficient module, naturally in both variables. -/
@[implicit_reducible]
def coefficientFunctor : ModuleCat.{v} R ⥤
    MixedComplex (ModuleCat.{w} R) ⥤ MixedComplex (ModuleCat.{max v w} R) where
  obj M := ((ModuleCat.tensorBifunctorAt R).obj M).mapMixedComplex
  map f := ((ModuleCat.tensorBifunctorAt R).map f).mapMixedComplex
  map_id M := by
    rw [CategoryTheory.Functor.map_id, NatTrans.mapMixedComplex_id]
  map_comp f g := by
    rw [CategoryTheory.Functor.map_comp, NatTrans.mapMixedComplex_comp]

instance : (coefficientFunctor R : ModuleCat.{v} R ⥤
    MixedComplex (ModuleCat.{w} R) ⥤ MixedComplex (ModuleCat.{max v w} R)).Additive where
  map_add {M N f g} := by
    change (((ModuleCat.tensorBifunctorAt R).map (f + g)).mapMixedComplex) =
      ((ModuleCat.tensorBifunctorAt R).map f).mapMixedComplex +
        ((ModuleCat.tensorBifunctorAt R).map g).mapMixedComplex
    rw [CategoryTheory.Functor.map_add, NatTrans.mapMixedComplex_add]

instance (M : ModuleCat.{v} R) : ((coefficientFunctor R).obj M).Additive :=
  inferInstanceAs (((ModuleCat.tensorBifunctorAt R).obj M).mapMixedComplex.Additive)

@[simp]
theorem coefficientFunctor_obj_X (M : ModuleCat.{v} R)
    (K : MixedComplex (ModuleCat.{w} R)) (n : ℕ) :
    (((coefficientFunctor R).obj M).obj K).underlying.X n =
      ModuleCat.tensorObjAt R M (K.underlying.X n) :=
  rfl

/-- The chain differential changes the complex factor and keeps the coefficient. -/
@[simp]
theorem coefficientFunctor_d_tmul (M : ModuleCat.{v} R)
    (K : MixedComplex (ModuleCat.{w} R)) (i j : ℕ)
    (m : M) (x : K.underlying.X i) :
    ((((coefficientFunctor R).obj M).obj K).underlying.d i j).hom (m ⊗ₜ[R] x) =
      m ⊗ₜ[R] (K.underlying.d i j).hom x := by
  change TensorProduct.map (LinearMap.id : M →ₗ[R] M) (K.underlying.d i j).hom
    (m ⊗ₜ[R] x) = _
  exact TensorProduct.map_tmul _ _ _ _

/-- The mixed operator changes the complex factor and keeps the coefficient. -/
@[simp]
theorem coefficientFunctor_B_tmul (M : ModuleCat.{v} R)
    (K : MixedComplex (ModuleCat.{w} R)) (n : ℕ)
    (m : M) (x : K.underlying.X n) :
    ((((coefficientFunctor R).obj M).obj K).B n).hom (m ⊗ₜ[R] x) =
      m ⊗ₜ[R] (K.B n).hom x := by
  change TensorProduct.map (LinearMap.id : M →ₗ[R] M) (K.B n).hom
    (m ⊗ₜ[R] x) = _
  exact TensorProduct.map_tmul _ _ _ _

@[simp]
theorem coefficientFunctor_map_f_tmul {M N : ModuleCat.{v} R} (f : M ⟶ N)
    (K : MixedComplex (ModuleCat.{w} R)) (n : ℕ)
    (m : M) (x : K.underlying.X n) :
    ((((coefficientFunctor R).map f).app K).underlying.f n).hom (m ⊗ₜ[R] x) =
      f.hom m ⊗ₜ[R] x := by
  change TensorProduct.map f.hom (LinearMap.id : K.underlying.X n →ₗ[R] K.underlying.X n)
    (m ⊗ₜ[R] x) = _
  exact TensorProduct.map_tmul _ _ _ _

@[simp]
theorem coefficientFunctor_obj_map_f_tmul (M : ModuleCat.{v} R)
    {K L : MixedComplex (ModuleCat.{w} R)} (f : K ⟶ L) (n : ℕ)
    (m : M) (x : K.underlying.X n) :
    ((((coefficientFunctor R).obj M).map f).underlying.f n).hom (m ⊗ₜ[R] x) =
      m ⊗ₜ[R] (f.underlying.f n).hom x := by
  change TensorProduct.map (LinearMap.id : M →ₗ[R] M) (f.underlying.f n).hom
    (m ⊗ₜ[R] x) = _
  exact TensorProduct.map_tmul _ _ _ _

/-- The uncurried functor uses the actual maps of both tensor factors. -/
@[simp]
theorem coefficientFunctor_uncurry_map_f_tmul
    {X Y : ModuleCat.{v} R × MixedComplex (ModuleCat.{w} R)} (f : X ⟶ Y) (n : ℕ)
    (m : X.1) (x : X.2.underlying.X n) :
    (((Functor.uncurry.obj (coefficientFunctor R)).map f).underlying.f n).hom
        (m ⊗ₜ[R] x) =
      f.1.hom m ⊗ₜ[R] (f.2.underlying.f n).hom x := by
  change TensorProduct.map (LinearMap.id : Y.1 →ₗ[R] Y.1) (f.2.underlying.f n).hom
      (TensorProduct.map f.1.hom
        (LinearMap.id : X.2.underlying.X n →ₗ[R] X.2.underlying.X n) (m ⊗ₜ[R] x)) = _
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
  rfl

/-- Eigenvector identities of a mixed-complex endomorphism transport to pure tensors.
The coefficient may be torsion or nonflat. -/
theorem coefficientFunctor_eigenvector_tmul (M : ModuleCat.{v} R)
    (K : MixedComplex (ModuleCat.{w} R)) (f : K ⟶ K) (n : ℕ)
    (m : M) (x : K.underlying.X n) (a : R)
    (hx : (f.underlying.f n).hom x = a • x) :
    ((((coefficientFunctor R).obj M).map f).underlying.f n).hom (m ⊗ₜ[R] x) =
      a • (m ⊗ₜ[R] x) := by
  rw [coefficientFunctor_obj_map_f_tmul, hx, TensorProduct.tmul_smul]

/-- Tensoring a map into a rescaled target retains its actual chain components and the
integer factor in its mixed-operator compatibility. -/
@[simp]
theorem coefficientFunctor_mapRescaledHom_f_tmul (M : ModuleCat.{v} R) (a : ℤ)
    {K L : MixedComplex (ModuleCat.{w} R)} (f : K ⟶ (rescaleBFunctor a).obj L)
    (n : ℕ) (m : M) (x : K.underlying.X n) :
    ((((ModuleCat.tensorBifunctorAt R).obj M).mapRescaledMixedComplexHom a f).underlying.f n).hom
        (m ⊗ₜ[R] x) =
      m ⊗ₜ[R] (f.underlying.f n).hom x := by
  rw [Functor.mapRescaledMixedComplexHom_underlying]
  change TensorProduct.map (LinearMap.id : M →ₗ[R] M) (f.underlying.f n).hom
    (m ⊗ₜ[R] x) = _
  exact TensorProduct.map_tmul _ _ _ _

/-- Apply the existing Connes SBI functor to the tensor mixed complex. -/
@[implicit_reducible]
def coefficientSBIFunctor : ModuleCat.{v} R ⥤
    MixedComplex (ModuleCat.{w} R) ⥤ NatSBIDiagram (A := ModuleCat.{max v w} R) :=
  coefficientFunctor R ⋙
    (Functor.whiskeringRight (MixedComplex (ModuleCat.{w} R))
      (MixedComplex (ModuleCat.{max v w} R))
        (NatSBIDiagram (A := ModuleCat.{max v w} R))).obj
          (connesSBIDiagramFunctor (C := ModuleCat.{max v w} R))

/-- The tensor mixed complex has an exact SBI sequence for every coefficient module. -/
theorem coefficientSBIFunctor_exact (M : ModuleCat.{v} R)
    (K : MixedComplex (ModuleCat.{w} R)) :
    (((coefficientSBIFunctor R).obj M).obj K).Exact :=
  ((((coefficientFunctor R).obj M).obj K).connesSBIPresentation).sbiDiagram_exact

/-- The tensor SBI sequence retains its degree-zero and degree-one boundary properties. -/
theorem coefficientSBIFunctor_connectiveBoundary (M : ModuleCat.{v} R)
    (K : MixedComplex (ModuleCat.{w} R)) :
    (((coefficientSBIFunctor R).obj M).obj K).ConnectiveBoundary :=
  ((((coefficientFunctor R).obj M).obj K).connesSBIPresentation).sbiDiagram_connectiveBoundary

/-- The ordinary map is homology of the actual coefficient map on the underlying complex. -/
@[simp]
theorem coefficientSBIFunctor_map_hMap {M N : ModuleCat.{v} R} (f : M ⟶ N)
    (K : MixedComplex (ModuleCat.{w} R)) (n : ℕ) :
    (((coefficientSBIFunctor R).map f).app K).hMap n =
      HomologicalComplex.homologyMap (((coefficientFunctor R).map f).app K).underlying n :=
  rfl

/-- The cyclic map is homology of the canonical total map of the coefficient morphism. -/
theorem coefficientSBIFunctor_map_hcMap {M N : ModuleCat.{v} R} (f : M ⟶ N)
    (K : MixedComplex (ModuleCat.{w} R)) (n : ℕ) :
    (((coefficientSBIFunctor R).map f).app K).hcMap n =
      (connesHomologyFunctor (C := ModuleCat.{max v w} R) n).map
        (((coefficientFunctor R).map f).app K) := by
  change (connesCyclicMap (((coefficientFunctor R).map f).app K)).hcMap n = _
  exact connesCyclicMap_hcMap _ n

/-- Ordinary homology classes transport through the cycle map of the actual tensor map. -/
@[reassoc]
theorem coefficientSBIFunctor_hMap_on_cycles {M N : ModuleCat.{v} R} (f : M ⟶ N)
    (K : MixedComplex (ModuleCat.{w} R)) (n : ℕ) :
    (((coefficientFunctor R).obj M).obj K).underlying.homologyπ n ≫
        (((coefficientSBIFunctor R).map f).app K).hMap n =
      HomologicalComplex.cyclesMap (((coefficientFunctor R).map f).app K).underlying n ≫
        (((coefficientFunctor R).obj N).obj K).underlying.homologyπ n := by
  rw [coefficientSBIFunctor_map_hMap]
  exact HomologicalComplex.homologyπ_naturality _ n

/-- On an ordinary tensor-complex cycle, inclusion followed by the SBI boundary gives
the original tensor mixed operator on its homology class. -/
@[reassoc]
theorem coefficientSBIFunctor_I_B_on_cycles (M : ModuleCat.{v} R)
    (K : MixedComplex (ModuleCat.{w} R)) (n : ℕ) :
    (((coefficientFunctor R).obj M).obj K).underlying.homologyπ n ≫
        (((coefficientSBIFunctor R).obj M).obj K).I n ≫
        (((coefficientSBIFunctor R).obj M).obj K).B n =
      (((coefficientFunctor R).obj M).obj K).cyclesB n ≫
        (((coefficientFunctor R).obj M).obj K).underlying.homologyπ (n + 1) := by
  let L := ((coefficientFunctor R).obj M).obj K
  change L.underlying.homologyπ n ≫ L.connesCyclicData.I n ≫ L.connesCyclicData.B n = _
  rw [L.connes_I_comp_B_eq_homologyB]
  exact L.homologyπ_homologyB n

/-- Cyclic homology classes transport through the canonical total chain map. -/
@[reassoc]
theorem coefficientSBIFunctor_hcMap_on_cycles {M N : ModuleCat.{v} R} (f : M ⟶ N)
    (K : MixedComplex (ModuleCat.{w} R)) (n : ℕ) :
    ((connesTotalFunctor (C := ModuleCat.{max v w} R)).obj
        (((coefficientFunctor R).obj M).obj K)).homologyπ n ≫
        (((coefficientSBIFunctor R).map f).app K).hcMap n =
      HomologicalComplex.cyclesMap
          ((connesTotalFunctor (C := ModuleCat.{max v w} R)).map
            (((coefficientFunctor R).map f).app K)) n ≫
        ((connesTotalFunctor (C := ModuleCat.{max v w} R)).obj
          (((coefficientFunctor R).obj N).obj K)).homologyπ n := by
  rw [coefficientSBIFunctor_map_hcMap]
  exact HomologicalComplex.homologyπ_naturality _ n

/-- On representatives, the SBI boundary commutes with change of coefficients through the
actual cycle map of the canonical total complex. -/
@[reassoc]
theorem coefficientSBIFunctor_B_on_cycles {M N : ModuleCat.{v} R} (f : M ⟶ N)
    (K : MixedComplex (ModuleCat.{w} R)) (n : ℕ) :
    (((connesTotalFunctor (C := ModuleCat.{max v w} R)).obj
        (((coefficientFunctor R).obj M).obj K)).homologyπ n ≫
          (((coefficientSBIFunctor R).obj M).obj K).B n) ≫
        (((coefficientSBIFunctor R).map f).app K).hMap (n + 1) =
      HomologicalComplex.cyclesMap
          ((connesTotalFunctor (C := ModuleCat.{max v w} R)).map
            (((coefficientFunctor R).map f).app K)) n ≫
        ((connesTotalFunctor (C := ModuleCat.{max v w} R)).obj
          (((coefficientFunctor R).obj N).obj K)).homologyπ n ≫
        (((coefficientSBIFunctor R).obj N).obj K).B n := by
  rw [Category.assoc, (((coefficientSBIFunctor R).map f).app K).B_naturality,
    ← Category.assoc, coefficientSBIFunctor_hcMap_on_cycles, Category.assoc]

end MixedComplex
