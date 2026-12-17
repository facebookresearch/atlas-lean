/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplexAugmentation
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Additive

/-!
# Compatible generator maps between original Koszul models in independent universes

The existing Koszul differential is natural for a linear generator map `a` satisfying the
structural functional equation `y.comp a = x`. Native universe lifting places the two original
complexes in a common module category, including an independently chosen ambient height.
The degree component is the existing exterior-power map. Identity, composition, original
wedge and augmentation readers are retained, without an invertibility assumption on `a`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace KoszulComplex

universe u v w h

variable (R : Type u) [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

private theorem liftedSource_d (x : M →ₗ[R] R) (n : ℕ) :
    (((ModuleCat.uliftFunctor.{max u v w h, max u v} R).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (complex R M x)).d (n + 1) n =
      (ModuleCat.uliftFunctor.{max u v w h, max u v} R).map (ModuleCat.ofHom (differential R M x n)) := by
  change (ModuleCat.uliftFunctor.{max u v w h, max u v} R).map ((complex R M x).d (n + 1) n) = _
  exact congrArg (ModuleCat.uliftFunctor.{max u v w h, max u v} R).map
    (complex_d_succ R M x n)

private theorem liftedTarget_d (y : N →ₗ[R] R) (n : ℕ) :
    (((ModuleCat.uliftFunctor.{max u v w h, max u w} R).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (complex R N y)).d (n + 1) n =
      (ModuleCat.uliftFunctor.{max u v w h, max u w} R).map (ModuleCat.ofHom (differential R N y n)) := by
  change (ModuleCat.uliftFunctor.{max u v w h, max u w} R).map ((complex R N y).d (n + 1) n) = _
  exact congrArg (ModuleCat.uliftFunctor.{max u v w h, max u w} R).map
    (complex_d_succ R N y n)

/-- The actual compatible linear generator map between the two original lifted Koszul models. -/
def liftedGeneratorMap (x : M →ₗ[R] R) (y : N →ₗ[R] R) (a : M →ₗ[R] N)
    (hxy : y.comp a = x) : ((ModuleCat.uliftFunctor.{max u v w h, max u v} R).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (complex R M x) ⟶
      ((ModuleCat.uliftFunctor.{max u v w h, max u w} R).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (complex R N y) :=
  ChainComplex.ofHom
    (fun n => ModuleCat.ofHom (X := (((ModuleCat.uliftFunctor.{max u v w h, max u v} R).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (complex R M x)).X n)
      (Y := (((ModuleCat.uliftFunctor.{max u v w h, max u w} R).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (complex R N y)).X n)
      ((ULift.moduleEquiv :
          ULift.{max u v w h} (⋀[R]^n N) ≃ₗ[R] (⋀[R]^n N)).symm.toLinearMap.comp
        ((exteriorPower.map n a).comp
          (ULift.moduleEquiv :
            ULift.{max u v w h} (⋀[R]^n M) ≃ₗ[R] (⋀[R]^n M)).toLinearMap)))
    (fun n => by
      rw [liftedSource_d.{u, v, w, h}, liftedTarget_d.{u, v, w, h}]
      apply ModuleCat.hom_ext
      apply LinearMap.ext; intro z
      change ULift.up (differential R N y n (exteriorPower.map (n + 1) a z.down)) =
        ULift.up (exteriorPower.map n a (differential R M x n z.down))
      exact congrArg ULift.up
        (LinearMap.congr_fun (differential_naturality R M x y a hxy n) z.down))

/-- Every degree component retains the original native exterior map. -/
@[simp]
theorem liftedGeneratorMap_apply (x : M →ₗ[R] R) (y : N →ₗ[R] R) (a : M →ₗ[R] N)
    (hxy : y.comp a = x) (n : ℕ) (z : (((ModuleCat.uliftFunctor.{max u v w h, max u v} R).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (complex R M x)).X n) :
    ((liftedGeneratorMap.{u, v, w, h} R x y a hxy).f n).hom z =
      ULift.up (exteriorPower.map n a z.down) := rfl

/-- An original wedge is mapped by the given generator map before its native universe lift. -/
theorem liftedGeneratorMap_ιMulti (x : M →ₗ[R] R) (y : N →ₗ[R] R) (a : M →ₗ[R] N)
    (hxy : y.comp a = x) (n : ℕ) (z : Fin n → M) :
    ((liftedGeneratorMap.{u, v, w, h} R x y a hxy).f n).hom (ULift.up (exteriorPower.ιMulti R n z)) =
      ULift.up (exteriorPower.ιMulti R n (a ∘ z)) := by
  change ULift.up.{max u v w h, max u w}
      (exteriorPower.map n a (exteriorPower.ιMulti R n z)) =
    ULift.up.{max u v w h, max u w} (exteriorPower.ιMulti R n (a ∘ z))
  exact congrArg (ULift.up.{max u v w h, max u w})
    (exteriorPower.map_apply_ιMulti a z)

/-- The original degree-zero scalar reader is unchanged by compatible generator change. -/
theorem liftedGeneratorMap_zeroEquiv (x : M →ₗ[R] R) (y : N →ₗ[R] R) (a : M →ₗ[R] N)
    (hxy : y.comp a = x) (z : (((ModuleCat.uliftFunctor.{max u v w h, max u v} R).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (complex R M x)).X 0) :
    exteriorPower.zeroEquiv R N ((((liftedGeneratorMap.{u, v, w, h} R x y a hxy).f 0).hom z).down) =
      exteriorPower.zeroEquiv R M z.down := by
  change exteriorPower.zeroEquiv R N (exteriorPower.map 0 a z.down) =
    exteriorPower.zeroEquiv R M z.down
  exact LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality a) z.down

/-- Structural functional compatibility gives the actual inclusion of augmentation ideals. -/
theorem ideal_le_of_compatible (x : M →ₗ[R] R) (y : N →ₗ[R] R) (a : M →ₗ[R] N)
    (hxy : y.comp a = x) : ideal R M x ≤ ideal R N y := by
  rintro r ⟨m, rfl⟩
  exact ⟨a m, LinearMap.congr_fun hxy m⟩

/-- The original target augmentation reads the same scalar through its actual quotient. -/
theorem liftedGeneratorMap_augmentation_reader (x : M →ₗ[R] R) (y : N →ₗ[R] R)
    (a : M →ₗ[R] N) (hxy : y.comp a = x) (z : (((ModuleCat.uliftFunctor.{max u v w h, max u v} R).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (complex R M x)).X 0) :
    ((augmentation R N y).f 0).hom ((((liftedGeneratorMap.{u, v, w, h} R x y a hxy).f 0).hom z).down) =
      ULift.up (Ideal.Quotient.mk (ideal R N y) (exteriorPower.zeroEquiv R M z.down)) := by
  let m0 : ⋀[R]^0 M := z.down
  let n0 : ⋀[R]^0 N := exteriorPower.map 0 a m0
  change ((augmentation R N y).f 0).hom n0 =
    ULift.up.{max u w, u} (Ideal.Quotient.mk (ideal R N y) (exteriorPower.zeroEquiv R M m0))
  exact (augmentation_f_zero_apply R N y n0).trans
    ((augmentationLinearLifted_apply R N y n0).trans
      ((congrArg (ULift.up.{max u w, u}) (augmentationLinear_apply R N y n0)).trans
        (congrArg (fun t : R =>
          ULift.up.{max u w, u} (Ideal.Quotient.mk (ideal R N y) t))
            (LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality a) m0))))

/-- Native quotient-factor naturality retains both original degree-zero augmentations. -/
theorem liftedGeneratorMap_augmentation_factor (x : M →ₗ[R] R) (y : N →ₗ[R] R)
    (a : M →ₗ[R] N) (hxy : y.comp a = x) (z : (((ModuleCat.uliftFunctor.{max u v w h, max u v} R).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (complex R M x)).X 0) :
    ((augmentation R N y).f 0).hom ((((liftedGeneratorMap.{u, v, w, h} R x y a hxy).f 0).hom z).down) =
      ULift.up (Ideal.Quotient.factor (ideal_le_of_compatible R x y a hxy)
        (((augmentation R M x).f 0).hom z.down).down) := by
  rw [liftedGeneratorMap_augmentation_reader.{u, v, w, h}]
  let m0 : ⋀[R]^0 M := z.down
  change ULift.up.{max u w, u}
      (Ideal.Quotient.mk (ideal R N y) (exteriorPower.zeroEquiv R M m0)) =
    ULift.up.{max u w, u} (Ideal.Quotient.factor (ideal_le_of_compatible R x y a hxy)
      (((augmentation R M x).f 0).hom m0).down)
  have hAug : ((augmentation R M x).f 0).hom m0 =
      ULift.up.{max u v, u} (Ideal.Quotient.mk (ideal R M x) (exteriorPower.zeroEquiv R M m0)) :=
    (augmentation_f_zero_apply R M x m0).trans
      ((augmentationLinearLifted_apply R M x m0).trans
        (congrArg (ULift.up.{max u v, u}) (augmentationLinear_apply R M x m0)))
  have hDown : (((augmentation R M x).f 0).hom m0).down =
      Ideal.Quotient.mk (ideal R M x) (exteriorPower.zeroEquiv R M m0) :=
    congrArg (fun t : ULift.{max u v, u} (R ⧸ ideal R M x) => t.down) hAug
  exact (congrArg (ULift.up.{max u w, u})
    (Ideal.Quotient.factor_mk (ideal_le_of_compatible R x y a hxy)
      (exteriorPower.zeroEquiv R M m0)).symm).trans
        (congrArg (fun t : R ⧸ ideal R M x =>
          ULift.up.{max u w, u} (Ideal.Quotient.factor (ideal_le_of_compatible R x y a hxy) t))
            hDown.symm)

/-- The compatible identity gives the identity of the actual lifted original complex. -/
theorem liftedGeneratorMap_id (x : M →ₗ[R] R) :
    liftedGeneratorMap.{u, v, v, h} R x x LinearMap.id (by simp) = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext; intro z
  change ULift.up (exteriorPower.map n (LinearMap.id : M →ₗ[R] M) z.down) = z
  simp only [exteriorPower.map_id, LinearMap.id_apply, ULift.up_down] <;> rfl

universe z

variable {P : Type z} [AddCommGroup P] [Module R P]

/-- Actual compatible generator maps compose in source-first order at a common native height. -/
theorem liftedGeneratorMap_comp (x : M →ₗ[R] R) (y : N →ₗ[R] R) (q : P →ₗ[R] R)
    (a : M →ₗ[R] N) (b : N →ₗ[R] P) (hxy : y.comp a = x) (hyq : q.comp b = y) :
    liftedGeneratorMap.{u, v, w, max z h} R x y a hxy ≫
        liftedGeneratorMap.{u, w, z, max v h} R y q b hyq =
      liftedGeneratorMap.{u, v, z, max w h} R x q (b.comp a)
        (by rw [← LinearMap.comp_assoc, hyq, hxy]) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext; intro t
  change ULift.up (exteriorPower.map n b (exteriorPower.map n a t.down)) =
    ULift.up (exteriorPower.map n (b.comp a) t.down)
  simp only [exteriorPower.map_comp, LinearMap.comp_apply] <;> rfl

end KoszulComplex
