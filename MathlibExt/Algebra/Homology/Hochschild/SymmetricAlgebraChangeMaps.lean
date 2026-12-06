/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricNormalizationNaturality
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Algebra changes on algebra-linear Hochschild normalization

For a unital k-algebra homomorphism g : A → B and a g-semilinear coefficient map
f : M → N, applying f to the coefficient and g to every tensor tail is semilinear
over A → B. It therefore gives an A-linear chain map into restriction of scalars
of the B-linear Hochschild complex. The same construction works on normalized
chains and commutes strictly with normalization and its canonical section.

The ground ring, both algebras, and both coefficient modules have independent
universes. The chain maps lift the coefficients to a common height. No hypothesis
on flatness, injectivity or surjectivity of g or f is imposed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct

universe u v v' w w' z

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable {k : Type u} [CommRing k]
  {A : Type v} [CommRing A] [Algebra k A]
  {B : Type v'} [CommRing B] [Algebra k B]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module B N]
  [SMulCommClass k B N] [IsScalarTower k B N]

/-- A coefficient map semilinear over a k-algebra homomorphism is k-linear. The
ground-linearity law uses the commutation of g with the two structure maps from k. -/
def semilinearCoefficientGroundMap (g : A →ₐ[k] B)
    (f : M →ₛₗ[g.toRingHom] N) : M →ₗ[k] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r m := by
    rw [← IsScalarTower.algebraMap_smul A r m, f.map_smulₛₗ,
      g.commutes, IsScalarTower.algebraMap_smul B r (f m)]

/-- Restricting a semilinear coefficient map to ground scalars retains its values. -/
@[simp]
theorem semilinearCoefficientGroundMap_apply (g : A →ₐ[k] B)
    (f : M →ₛₗ[g.toRingHom] N) (m : M) :
    semilinearCoefficientGroundMap g f m = f m := rfl

/-- The ground coefficient map has the compatibility required by the native symmetric
Hochschild algebra/coefficient map. -/
theorem semilinearCoefficientGroundMap_smul (g : A →ₐ[k] B)
    (f : M →ₛₗ[g.toRingHom] N) (a : A) (m : M) :
    semilinearCoefficientGroundMap g f (a • m) =
      g a • semilinearCoefficientGroundMap g f m :=
  f.map_smulₛₗ a m

/-- The raw tensor map is semilinear over g, with the algebra action on the coefficient
head. Its underlying ground-linear map is the existing Hochschild tensor map. -/
def algebraRawChangeLevel (g : A →ₐ[k] B) (f : M →ₛₗ[g.toRingHom] N) (n : ℕ) :
    M ⊗[k] TensorPower k n A →ₛₗ[g.toRingHom] N ⊗[k] TensorPower k n B where
  toFun := ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom
    (semilinearCoefficientGroundMap g f) n
  map_add' x y := (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom
    (semilinearCoefficientGroundMap g f) n).map_add x y
  map_smul' a x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul m t =>
      change ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom
          (semilinearCoefficientGroundMap g f) n ((a • m) ⊗ₜ[k] t) =
        g a • ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom
          (semilinearCoefficientGroundMap g f) n (m ⊗ₜ[k] t)
      simp only [ModuleCat.Algebra.Hochschild.linearMap, TensorProduct.map_tmul,
        semilinearCoefficientGroundMap_apply, f.map_smulₛₗ]
      rfl
    | add x y hx hy =>
      simp only [smul_add, map_add, hx, hy]

/-- On a raw tensor word, the semilinear map applies f to the coefficient and g to each
algebra factor. -/
theorem algebraRawChangeLevel_tprod (g : A →ₐ[k] B) (f : M →ₛₗ[g.toRingHom] N)
    (n : ℕ) (m : M) (a : Fin n → A) :
    algebraRawChangeLevel g f n (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      f m ⊗ₜ[k] PiTensorProduct.tprod k (fun i => g (a i)) :=
  ModuleCat.Algebra.Hochschild.linearMap_tprod g.toNonUnitalAlgHom
    (semilinearCoefficientGroundMap g f) n m a

/-- The normalized tensor map is semilinear over g and uses its induced map on the
quotients by k · 1. -/
def algebraNormalizedChangeLevel (g : A →ₐ[k] B) (f : M →ₛₗ[g.toRingHom] N)
    (n : ℕ) :
    M ⊗[k] TensorPower k n (ModuleCat.Algebra.Hochschild.quotientCarrier k A) →ₛₗ[g.toRingHom]
      N ⊗[k] TensorPower k n (ModuleCat.Algebra.Hochschild.quotientCarrier k B) where
  toFun := ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap g.toLinearMap
    (semilinearCoefficientGroundMap g f) g.map_one n
  map_add' x y := (ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap g.toLinearMap
    (semilinearCoefficientGroundMap g f) g.map_one n).map_add x y
  map_smul' a x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul m t =>
      change ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap g.toLinearMap
          (semilinearCoefficientGroundMap g f) g.map_one n ((a • m) ⊗ₜ[k] t) =
        g a • ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap g.toLinearMap
          (semilinearCoefficientGroundMap g f) g.map_one n (m ⊗ₜ[k] t)
      simp only [ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap,
        TensorProduct.map_tmul, semilinearCoefficientGroundMap_apply, f.map_smulₛₗ]
      rfl
    | add x y hx hy =>
      simp only [smul_add, map_add, hx, hy]

/-- The normalized semilinear map has the factorwise quotient formula on representatives. -/
theorem algebraNormalizedChangeLevel_tprod (g : A →ₐ[k] B)
    (f : M →ₛₗ[g.toRingHom] N) (n : ℕ) (m : M) (a : Fin n → A) :
    algebraNormalizedChangeLevel g f n
        (m ⊗ₜ[k] PiTensorProduct.tprod k
          (fun i => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ (a i))) =
      f m ⊗ₜ[k] PiTensorProduct.tprod k
        (fun i => (ModuleCat.Algebra.Hochschild.unitSubmodule k B).mkQ (g (a i))) :=
  ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap_tmul_tprod g.toLinearMap
    (semilinearCoefficientGroundMap g f) g.map_one n m a

/-- Factorwise normalization commutes with semilinear algebra changes on the original
coefficient carriers, before any universe lift. -/
theorem algebraNormalizedChangeLevel_normalization (g : A →ₐ[k] B)
    (f : M →ₛₗ[g.toRingHom] N) (n : ℕ) (x : M ⊗[k] TensorPower k n A) :
    algebraNormalizedChangeLevel g f n (algebraNormalizationLevelMap k A M n x) =
      algebraNormalizationLevelMap k B N n (algebraRawChangeLevel g f n x) :=
  DFunLike.congr_fun
    (ModuleCat.Algebra.Hochschild.normalizationLevelMap_naturality g.toLinearMap
      (semilinearCoefficientGroundMap g f) g.map_one n) x

/-- Lift a semilinear coefficient map to the common height of the two algebras and the two
coefficient modules. It retains the same algebra homomorphism and coefficient values. -/
def liftAlgebraCoefficientMap (g : A →ₐ[k] B) (f : M →ₛₗ[g.toRingHom] N) :
    ULift.{max u v v' w w' z} M →ₛₗ[g.toRingHom]
      ULift.{max u v v' w w' z} N where
  toFun m := ULift.up (f m.down)
  map_add' m m' := congrArg ULift.up (f.map_add m.down m'.down)
  map_smul' a m := congrArg ULift.up (f.map_smulₛₗ a m.down)

/-- The lifted semilinear coefficient map evaluates to the lift of the original value. -/
@[simp]
theorem liftAlgebraCoefficientMap_up (g : A →ₐ[k] B) (f : M →ₛₗ[g.toRingHom] N)
    (m : M) : liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f (ULift.up m) =
      ULift.up (f m) := rfl

/-- Algebra-linear raw Hochschild chains are covariant under a semilinear coefficient map.
The target is the B-linear complex restricted along the actual ring homomorphism of g. -/
def algebraRawChangeMapAt (g : A →ₐ[k] B) (f : M →ₛₗ[g.toRingHom] N) :
    algebraRawComplex k A (ULift.{max u v v' w w' z} M) ⟶
      ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (algebraRawComplex k B (ULift.{max u v v' w w' z} N)) :=
  ChainComplex.ofHom
    (fun n => ModuleCat.semilinearMapAddEquiv g.toRingHom
      (ModuleCat.of A (ULift.{max u v v' w w' z} M ⊗[k] TensorPower k n A))
      (ModuleCat.of B (ULift.{max u v v' w w' z} N ⊗[k] TensorPower k n B))
      (algebraRawChangeLevel g (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f) n)) (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hbA : (algebraRawComplex k A (ULift.{max u v v' w w' z} M)).d (n + 1) n =
        ModuleCat.ofHom (algebraBoundary k A (ULift.{max u v v' w w' z} M) n) :=
      ChainComplex.of_d _ _ _
    have hbB : (algebraRawComplex k B (ULift.{max u v v' w w' z} N)).d (n + 1) n =
        ModuleCat.ofHom (algebraBoundary k B (ULift.{max u v v' w w' z} N) n) :=
      ChainComplex.of_d _ _ _
    change ((ModuleCat.restrictScalars g.toRingHom).map
      ((algebraRawComplex k B (ULift.{max u v v' w w' z} N)).d (n + 1) n)).hom
        (algebraRawChangeLevel g (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f)
          (n + 1) x) =
      algebraRawChangeLevel g (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f) n
        (((algebraRawComplex k A (ULift.{max u v v' w w' z} M)).d (n + 1) n).hom x)
    rw [hbA, hbB]
    let f₀ := semilinearCoefficientGroundMap g
      (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f)
    have h := ConcreteCategory.congr_hom
      ((coefficientChainMap g f₀ (semilinearCoefficientGroundMap_smul g
        (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f))).comm (n + 1) n) x
    change algebraBoundary k B (ULift.{max u v v' w w' z} N) n
        (algebraRawChangeLevel g (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f)
          (n + 1) x) =
      algebraRawChangeLevel g (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f) n
        (algebraBoundary k A (ULift.{max u v v' w w' z} M) n x)
    exact h)

/-- The semilinear normalized tensor maps are a chain map to the restricted B-linear
normalized complex. The differential is the existing descended Hochschild differential. -/
def algebraNormalizedChangeMapAt (g : A →ₐ[k] B) (f : M →ₛₗ[g.toRingHom] N) :
    algebraNormalizedChainComplex k A (ULift.{max u v v' w w' z} M) ⟶
      ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (algebraNormalizedChainComplex k B (ULift.{max u v v' w w' z} N)) :=
  ChainComplex.ofHom
    (fun n => ModuleCat.semilinearMapAddEquiv g.toRingHom
      (ModuleCat.of A (ULift.{max u v v' w w' z} M ⊗[k]
        TensorPower k n (ModuleCat.Algebra.Hochschild.quotientCarrier k A)))
      (ModuleCat.of B (ULift.{max u v v' w w' z} N ⊗[k]
        TensorPower k n (ModuleCat.Algebra.Hochschild.quotientCarrier k B)))
      (algebraNormalizedChangeLevel g
        (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f) n)) (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hbA :
        (algebraNormalizedChainComplex k A (ULift.{max u v v' w w' z} M)).d (n + 1) n =
          ModuleCat.ofHom (algebraNormalizedBoundary k A
            (ULift.{max u v v' w w' z} M) n) := ChainComplex.of_d _ _ _
    have hbB :
        (algebraNormalizedChainComplex k B (ULift.{max u v v' w w' z} N)).d (n + 1) n =
          ModuleCat.ofHom (algebraNormalizedBoundary k B
            (ULift.{max u v v' w w' z} N) n) := ChainComplex.of_d _ _ _
    change ((ModuleCat.restrictScalars g.toRingHom).map
      ((algebraNormalizedChainComplex k B
        (ULift.{max u v v' w w' z} N)).d (n + 1) n)).hom
        (algebraNormalizedChangeLevel g
          (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f) (n + 1) x) =
      algebraNormalizedChangeLevel g (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f) n
        (((algebraNormalizedChainComplex k A
          (ULift.{max u v v' w w' z} M)).d (n + 1) n).hom x)
    rw [hbA, hbB]
    let f₀ := semilinearCoefficientGroundMap g
      (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f)
    have h := ConcreteCategory.congr_hom
      ((normalizedCoefficientMap g f₀
        (semilinearCoefficientGroundMap_smul g
          (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f))).comm (n + 1) n) x
    simp only [normalizedCoefficientMap_f] at h
    change algebraNormalizedBoundary k B (ULift.{max u v v' w w' z} N) n
        (algebraNormalizedChangeLevel g
          (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f) (n + 1) x) =
      algebraNormalizedChangeLevel g (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f) n
        (algebraNormalizedBoundary k A (ULift.{max u v v' w w' z} M) n x)
    exact h)

/-- The algebra-linear change map and normalization form a commuting chain-map square
after restriction of scalars along g. -/
@[reassoc]
theorem algebraNormalizationProjection_changeMapAt (g : A →ₐ[k] B)
    (f : M →ₛₗ[g.toRingHom] N) :
    algebraNormalizationProjection k A (ULift.{max u v v' w w' z} M) ≫
        algebraNormalizedChangeMapAt.{u, v, v', w, w', z} g f =
      algebraRawChangeMapAt.{u, v, v', w, w', z} g f ≫
        ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex (ComplexShape.down ℕ)).map
          (algebraNormalizationProjection k B (ULift.{max u v v' w w' z} N)) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact algebraNormalizedChangeLevel_normalization g
    (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f) n x

/-- The canonical A-linear normalization section also commutes strictly with algebra
change. Restriction of scalars is applied to the actual target section. -/
@[reassoc]
theorem algebraNormalizationInverse_changeMapAt (g : A →ₐ[k] B)
    (f : M →ₛₗ[g.toRingHom] N) :
    algebraNormalizedChangeMapAt.{u, v, v', w, w', z} g f ≫
        ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex (ComplexShape.down ℕ)).map
          (algebraNormalizationInverse k B (ULift.{max u v v' w w' z} N)) =
      algebraNormalizationInverse k A (ULift.{max u v v' w w' z} M) ≫
        algebraRawChangeMapAt.{u, v, v', w, w', z} g f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let f₀ := semilinearCoefficientGroundMap g
    (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f)
  have h := ConcreteCategory.congr_hom
    (congrArg (fun φ => φ.f n)
      (normalizationInverse_coefficientMap g f₀
        (semilinearCoefficientGroundMap_smul g
          (liftAlgebraCoefficientMap.{u, v, v', w, w', z} g f)))) x
  simp only [HomologicalComplex.comp_f, normalizedCoefficientMap_f,
    coefficientChainMap_f, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    LinearMap.comp_apply] at h
  exact h

/-- The algebra-linear raw change map commutes with the normalization projector. -/
@[reassoc]
theorem algebraRawNativeNormalizationProjector_changeMapAt (g : A →ₐ[k] B)
    (f : M →ₛₗ[g.toRingHom] N) :
    algebraRawChangeMapAt.{u, v, v', w, w', z} g f ≫
        ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex (ComplexShape.down ℕ)).map
          (algebraRawNativeNormalizationProjector k B (ULift.{max u v v' w w' z} N)) =
      algebraRawNativeNormalizationProjector k A (ULift.{max u v v' w w' z} M) ≫
        algebraRawChangeMapAt.{u, v, v', w, w', z} g f := by
  rw [← algebraNormalizationProjection_inverse, ← algebraNormalizationProjection_inverse]
  simp only [Functor.map_comp]
  rw [← Category.assoc, ← algebraNormalizationProjection_changeMapAt,
    Category.assoc, algebraNormalizationInverse_changeMapAt, ← Category.assoc]

end ModuleCat.Algebra.Hochschild.Symmetric
