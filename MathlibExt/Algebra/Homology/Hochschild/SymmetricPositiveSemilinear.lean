/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricAlgebraComplex
public import MathlibExt.Algebra.Homology.Hochschild.CoefficientMapFunctoriality
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive

/-!
# Semilinear maps of the original algebra-linear positive shuffle complex

Let `k` be commutative, `A,B` commutative `k`-algebras, and `M,N` their original
coefficient modules. An algebra map `g : A →ₐ[k] B` and a `k`-linear coefficient map
`f : M →ₗ[k] N` with `f(a • m) = g(a) • f(m)` give an actual `A`-linear chain map
from the positive shuffle quotient for `(A,M)` to the quotient for `(B,N)` restricted
along `g`. Its components retain the original tensor map and quotient projections.

The coefficient action proves semilinearity before descent. The existing positive
image-preservation theorem earns the quotient map, and the existing Hochschild chain
map earns differential compatibility. No flatness or comparison isomorphism is an input.
The relation remains the sum of shuffle images with both factors of positive degree.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct

universe u v v' z

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable {k : Type u} [CommRing k]
  {A : Type v} [CommRing A] [Algebra k A]
  {B : Type v'} [CommRing B] [Algebra k B]
  {M N : Type (max u v v' z)} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module B N]
  [SMulCommClass k A M] [SMulCommClass k B N]
  [IsScalarTower k A M] [IsScalarTower k B N]

local instance semilinearCoefficientTensorStructure :
    MonoidalCategoryStruct (ModuleCat.{max u v v' z} k) :=
  ModuleCat.UniverseTensor.tensorStructure.{u, max v v' z} (R := k)

local instance semilinearCoefficientMonoidalCategory :
    MonoidalCategory (ModuleCat.{max u v v' z} k) :=
  ModuleCat.UniverseTensor.monoidalCategory.{u, max v v' z} (R := k)

local instance semilinearCoefficientMonoidalPreadditive :
    MonoidalPreadditive (ModuleCat.{max u v v' z} k) :=
  ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v v' z} (R := k)

local instance semilinearCoefficientMonoidalLinear :
    MonoidalLinear k (ModuleCat.{max u v v' z} k) :=
  ModuleCat.UniverseTensor.monoidalLinear.{u, max v v' z} (R := k)

/-- The original coefficient-first tensor map respects the specified algebra action. -/
theorem algebraCoefficientTensorMap_smul (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) (a : A)
    (x : M ⊗[k] TensorPower k n A) :
    ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n (a • x) =
      g a • ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro m t
    simp only [TensorProduct.smul_tmul', ModuleCat.Algebra.Hochschild.linearMap,
      TensorProduct.map_tmul, hf]
  · intro x y hx hy
    simp only [smul_add, map_add, hx, hy]

/-- The existing tensor map, with its earned semilinearity along `g`. -/
def algebraCoefficientTensorMap (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    M ⊗[k] TensorPower k n A →ₛₗ[g.toRingHom] N ⊗[k] TensorPower k n B where
  toFun := ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n
  map_add' := (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n).map_add
  map_smul' := algebraCoefficientTensorMap_smul g f hf n

@[simp]
theorem algebraCoefficientTensorMap_apply (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ)
    (x : M ⊗[k] TensorPower k n A) :
    algebraCoefficientTensorMap g f hf n x =
      ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x := rfl

@[simp]
theorem algebraCoefficientTensorMap_tprod (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) (m : M) (t : Fin n → A) :
    algebraCoefficientTensorMap g f hf n (m ⊗ₜ[k] PiTensorProduct.tprod k t) =
      f m ⊗ₜ[k] PiTensorProduct.tprod k (fun i => g (t i)) :=
  ModuleCat.Algebra.Hochschild.linearMap_tprod g.toNonUnitalAlgHom f n m t

/-- The original raw tensor map is algebra-linear into the restricted target. -/
def algebraRawCoefficientMapComponent (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    (algebraRawComplex k A M).X n ⟶
      (ModuleCat.restrictScalars g.toRingHom).obj ((algebraRawComplex k B N).X n) :=
  ModuleCat.ofHom
    { toFun := algebraCoefficientTensorMap g f hf n
      map_add' := (algebraCoefficientTensorMap g f hf n).map_add
      map_smul' := fun a x => by
        change algebraCoefficientTensorMap g f hf n (a • x) =
          g a • algebraCoefficientTensorMap g f hf n x
        exact (algebraCoefficientTensorMap g f hf n).map_smulₛₗ a x }

@[simp]
theorem algebraRawCoefficientMapComponent_apply (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ)
    (x : M ⊗[k] TensorPower k n A) :
    (algebraRawCoefficientMapComponent g f hf n).hom x =
      ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x := rfl

/-- The raw algebra-linear components commute with the original adjacent boundaries. -/
theorem algebraRawCoefficientMapComponent_comm (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    algebraRawCoefficientMapComponent g f hf (n + 1) ≫
        (ModuleCat.restrictScalars g.toRingHom).map (algebraRawDifferential k B N n) =
      algebraRawDifferential k A M n ≫ algebraRawCoefficientMapComponent g f hf n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h := ConcreteCategory.congr_hom
    ((coefficientChainMap.{u, v, v', z} g f hf).comm (n + 1) n) x
  change algebraBoundary k B N n
      (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f (n + 1) x) =
    ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n
      (algebraBoundary k A M n x) at h ⊢
  exact h

/-- The same coefficient-first chain map in the original algebra-module categories. -/
def algebraRawCoefficientMap (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    algebraRawComplex k A M ⟶
      ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (algebraRawComplex k B N) :=
  ChainComplex.ofHom (fun n => algebraRawCoefficientMapComponent g f hf n) (by
    intro n
    simpa only [algebraRawComplex, Functor.mapHomologicalComplex_obj_d, ChainComplex.of_d]
      using algebraRawCoefficientMapComponent_comm g f hf n)

@[simp]
theorem algebraRawCoefficientMap_f_apply (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ)
    (x : M ⊗[k] TensorPower k n A) :
    ((algebraRawCoefficientMap g f hf).f n).hom x =
      ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x := rfl

/-- Original positive shuffle images are preserved as algebra submodules. -/
theorem algebraCoefficientTensorMap_relations (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    algebraPositiveRelations k A M n ≤
      (algebraPositiveRelations k B N n).comap (algebraCoefficientTensorMap g f hf n) := by
  intro x hx
  have h := positiveImages_coefficientMap.{u, v, v', z} g f hf n hx
  change ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x ∈
    rawPositiveRelations k B N n at h
  exact h

/-- Semilinear descent through the two original algebra-submodule quotients. -/
def algebraPositiveQuotientSemilinearMapComponent (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    (algebraPositiveQuotientComplex k A M).X n →ₛₗ[g.toRingHom]
      (algebraPositiveQuotientComplex k B N).X n :=
  (algebraPositiveRelations k A M n).mapQ (algebraPositiveRelations k B N n)
    (algebraCoefficientTensorMap g f hf n) (algebraCoefficientTensorMap_relations g f hf n)

@[simp]
theorem algebraPositiveQuotientSemilinearMapComponent_mk (g : A →ₐ[k] B)
    (f : M →ₗ[k] N) (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ)
    (x : M ⊗[k] TensorPower k n A) :
    algebraPositiveQuotientSemilinearMapComponent g f hf n
        ((algebraPositiveRelations k A M n).mkQ x) =
      (algebraPositiveRelations k B N n).mkQ
        (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x) := rfl

/-- The same descended map is `A`-linear into the actual restricted `B`-module. -/
def algebraPositiveQuotientMapComponent (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    (algebraPositiveQuotientComplex k A M).X n ⟶
      (ModuleCat.restrictScalars g.toRingHom).obj
        ((algebraPositiveQuotientComplex k B N).X n) :=
  ModuleCat.ofHom
    { toFun := algebraPositiveQuotientSemilinearMapComponent g f hf n
      map_add' := (algebraPositiveQuotientSemilinearMapComponent g f hf n).map_add
      map_smul' := fun a x => by
        change algebraPositiveQuotientSemilinearMapComponent g f hf n (a • x) =
          g a • algebraPositiveQuotientSemilinearMapComponent g f hf n x
        exact (algebraPositiveQuotientSemilinearMapComponent g f hf n).map_smulₛₗ a x }

@[simp]
theorem algebraPositiveQuotientMapComponent_mk (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ)
    (x : M ⊗[k] TensorPower k n A) :
    (algebraPositiveQuotientMapComponent g f hf n).hom
        ((algebraPositiveRelations k A M n).mkQ x) =
      (algebraPositiveRelations k B N n).mkQ
        (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x) := rfl

/-- Adjacent differentials commute by the original Hochschild coefficient chain map. -/
theorem algebraPositiveQuotientMapComponent_comm (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    algebraPositiveQuotientMapComponent g f hf (n + 1) ≫
        (ModuleCat.restrictScalars g.toRingHom).map
          (algebraPositiveQuotientDifferential k B N n) =
      algebraPositiveQuotientDifferential k A M n ≫
        algebraPositiveQuotientMapComponent g f hf n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  refine Quotient.inductionOn' q ?_
  intro x
  change (algebraPositiveRelations k B N n).mkQ
      (algebraBoundary k B N n
        (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f (n + 1) x)) =
    (algebraPositiveRelations k B N n).mkQ
      (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n
        (algebraBoundary k A M n x))
  have h := ConcreteCategory.congr_hom
    ((coefficientChainMap.{u, v, v', z} g f hf).comm (n + 1) n) x
  change algebraBoundary k B N n
      (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f (n + 1) x) =
    ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n
      (algebraBoundary k A M n x) at h
  exact congrArg (algebraPositiveRelations k B N n).mkQ h

/-- The actual algebra-linear positive shuffle map, restricted along the algebra map. -/
def algebraPositiveQuotientMap (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    algebraPositiveQuotientComplex k A M ⟶
      ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (algebraPositiveQuotientComplex k B N) :=
  ChainComplex.ofHom (fun n => algebraPositiveQuotientMapComponent g f hf n) (by
    intro n
    simpa only [algebraPositiveQuotientComplex, Functor.mapHomologicalComplex_obj_d,
      ChainComplex.of_d] using algebraPositiveQuotientMapComponent_comm g f hf n)

@[simp]
theorem algebraPositiveQuotientMap_f (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    (algebraPositiveQuotientMap g f hf).f n =
      algebraPositiveQuotientMapComponent g f hf n := rfl

/-- Every component retains the original tensor before the original quotient projection. -/
@[simp]
theorem algebraPositiveQuotientMap_f_mk (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ)
    (x : M ⊗[k] TensorPower k n A) :
    ((algebraPositiveQuotientMap g f hf).f n).hom
        ((algebraPositiveRelations k A M n).mkQ x) =
      (algebraPositiveRelations k B N n).mkQ
        (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x) := rfl

/-- The original algebra-linear raw projection commutes with the earned coefficient map. -/
@[reassoc]
theorem algebraPositiveQuotientMap_projection (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    algebraRawPositiveProjection k A M ≫ algebraPositiveQuotientMap g f hf =
      algebraRawCoefficientMap g f hf ≫
        ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex
          (ComplexShape.down ℕ)).map (algebraRawPositiveProjection k B N) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

end ModuleCat.Algebra.Hochschild.Symmetric
