/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.TopGeneratorCoordinates
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Actual top Koszul cycles, homology classes and determinant readers

The next exterior power of a module with an `n`-element basis vanishes. Consequently the
original tensor Koszul model has no incoming boundaries in degree `n`, for every coefficient
module. The native cycles-to-homology isomorphism and the earned tensor top coordinate give
an injective reader on actual homology. A basis wedge with coefficient `r` is made into a
class only after its actual outgoing differential has been proved zero. The generator
annihilator condition supplies such cycles. Native generator and coefficient chain maps
then act on these defined classes, without flatness or invertibility assumptions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct

namespace KoszulComplex

universe u v w h c

variable (R : Type u) [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

local notation "Uᴹ" => ModuleCat.uliftFunctor.{max u v w h, max u v} R
local notation "Uᴺ" => ModuleCat.uliftFunctor.{max u v w h, max u w} R
local notation "Kᴹ" x => (Uᴹ.mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex R M x)
local notation "Kᴺ" y => (Uᴺ.mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex R N y)
local notation "T" C => (ModuleCat.tensorBifunctorAt.{u, c, max u v w h} R).obj C
local notation "TKᴹ" C x => ((T C).mapHomologicalComplex (ComplexShape.down ℕ)).obj (Kᴹ x)
local notation "TKᴺ" C y => ((T C).mapHomologicalComplex (ComplexShape.down ℕ)).obj (Kᴺ y)

/-- A finite generator basis kills the next exterior power and every incoming top boundary. -/
theorem liftedGeneratorTensor_top_d_zero (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) :
    (TKᴹ C x).d (n + 1) n = 0 := by
  letI : Subsingleton (⋀[R]^(n + 1) M) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt (R := R) b b.span_eq
      (n + 1) (by simpa using Nat.lt_succ_self n)
  haveI : Subsingleton ((Kᴹ x).X (n + 1)) := by
    change Subsingleton (ULift (⋀[R]^(n + 1) M))
    infer_instance
  haveI : Subsingleton ((TKᴹ C x).X (n + 1)) := by
    change Subsingleton (C ⊗[R] (Kᴹ x).X (n + 1))
    infer_instance
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change ((TKᴹ C x).d (n + 1) n).hom z = 0
  rw [Subsingleton.elim z 0, map_zero]

/-- The generator annihilator condition proves the actual tensor top vector is a cycle. -/
theorem tensorTopVector_cycle (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) R M) (x : M →ₗ[R] R) (r : C)
    (hr : ∀ i, x (b i) • r = 0) :
    ((TKᴹ C x).sc (n + 1)).g.hom
      (r ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R (n + 1) b)) = 0 := by
  change ((TKᴹ C x).d (n + 1) ((ComplexShape.down ℕ).next (n + 1))).hom _ = 0
  rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (n + 1) n by simp)]
  have hd : (TKᴹ C x).d (n + 1) n =
      (T C).map (Uᴹ.map (ModuleCat.ofHom (differential R M x n))) := by
    change (T C).map (Uᴹ.map ((complex R M x).d (n + 1) n)) = _
    rw [complex_d_succ]
  rw [hd]
  change TensorProduct.map LinearMap.id
    (ULift.moduleEquiv.symm.toLinearMap.comp
      ((differential R M x n).comp ULift.moduleEquiv.toLinearMap))
        (r ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R (n + 1) b)) = 0
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  change r ⊗ₜ[R] ULift.moduleEquiv.symm
    (differential R M x n (exteriorPower.ιMulti R (n + 1) b)) = 0
  rw [differential_apply_ιMulti, map_sum, TensorProduct.tmul_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_smul, map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    smul_comm, hr i, smul_zero, TensorProduct.zero_tmul]

/-- The native chosen cycle of the original top vector, after its differential vanishes. -/
def tensorTopCycle (C : ModuleCat.{c} R) (n : ℕ) (b : Module.Basis (Fin n) R M)
    (x : M →ₗ[R] R) (r : C)
    (hr : ((TKᴹ C x).sc n).g.hom
      (r ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R n b)) = 0) : (TKᴹ C x).cycles n :=
  ((TKᴹ C x).sc n).moduleCatCyclesIso.inv.hom
    ⟨r ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R n b), hr⟩

/-- The chosen cycle retains the original tensor vector in the original degree object. -/
theorem tensorTopCycle_i (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) (r : C)
    (hr : ((TKᴹ C x).sc n).g.hom
      (r ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R n b)) = 0) :
    ((TKᴹ C x).iCycles n).hom (tensorTopCycle R C n b x r hr) =
      r ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R n b) := by
  exact congrArg (fun f : ((TKᴹ C x).sc n).moduleCatLeftHomologyData.K ⟶
    (TKᴹ C x).X n => f.hom
      ⟨r ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R n b), hr⟩)
    (((TKᴹ C x).sc n).moduleCatCyclesIso_inv_iCycles)

/-- The actual native top homology class of a proved original tensor cycle. -/
def tensorTopClass (C : ModuleCat.{c} R) (n : ℕ) (b : Module.Basis (Fin n) R M)
    (x : M →ₗ[R] R) (r : C)
    (hr : ((TKᴹ C x).sc n).g.hom
      (r ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R n b)) = 0) : (TKᴹ C x).homology n :=
  ((TKᴹ C x).homologyπ n).hom (tensorTopCycle R C n b x r hr)

/-- No incoming top boundaries permits a reader on actual native homology. -/
def tensorTopHomologyReader (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) :
    (TKᴹ C x).homology n →ₗ[R] C :=
  (generatorTensorTopCoordinateEquiv R C n b).toLinearMap.comp
    (((TKᴹ C x).iCycles n).hom.comp
      (((TKᴹ C x).isoHomologyπ (n + 1) n (by simp)
        (liftedGeneratorTensor_top_d_zero R C n b x)).inv.hom))

/-- The native top homology projection is read on its actual cycle representative. -/
theorem tensorTopHomologyReader_π (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) (z : (TKᴹ C x).cycles n) :
    tensorTopHomologyReader R C n b x (((TKᴹ C x).homologyπ n).hom z) =
      generatorTensorTopCoordinateEquiv R C n b (((TKᴹ C x).iCycles n).hom z) := by
  change generatorTensorTopCoordinateEquiv R C n b (((TKᴹ C x).iCycles n).hom
    (((TKᴹ C x).isoHomologyπ (n + 1) n (by simp)
      (liftedGeneratorTensor_top_d_zero R C n b x)).inv.hom
        (((TKᴹ C x).homologyπ n).hom z))) = _
  have hz := congrArg (fun f : (TKᴹ C x).cycles n ⟶ (TKᴹ C x).cycles n => f.hom z)
    ((TKᴹ C x).isoHomologyπ_hom_inv_id (n + 1) n (by simp)
      (liftedGeneratorTensor_top_d_zero R C n b x))
  change (((TKᴹ C x).isoHomologyπ (n + 1) n (by simp)
    (liftedGeneratorTensor_top_d_zero R C n b x)).inv.hom
      (((TKᴹ C x).homologyπ n).hom z)) = z at hz
  rw [hz]

/-- The class was defined from a proved cycle; its original coefficient is unchanged. -/
theorem tensorTopHomologyReader_class (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) (r : C)
    (hr : ((TKᴹ C x).sc n).g.hom
      (r ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R n b)) = 0) :
    tensorTopHomologyReader R C n b x (tensorTopClass R C n b x r hr) = r := by
  rw [tensorTopClass, tensorTopHomologyReader_π, tensorTopCycle_i,
    generatorTensorTopCoordinateEquiv_tmul]

/-- The actual top homology reader is injective, without a regularity hypothesis. -/
theorem tensorTopHomologyReader_injective (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) :
    Function.Injective (tensorTopHomologyReader R C n b x) := by
  intro z t hzt
  let e := (TKᴹ C x).isoHomologyπ (n + 1) n (by simp)
    (liftedGeneratorTensor_top_d_zero R C n b x)
  change generatorTensorTopCoordinateEquiv R C n b
    (((TKᴹ C x).iCycles n).hom (e.inv.hom z)) =
      generatorTensorTopCoordinateEquiv R C n b
        (((TKᴹ C x).iCycles n).hom (e.inv.hom t)) at hzt
  have hi : Function.Injective (((TKᴹ C x).iCycles n).hom) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have h := congrArg (fun q => e.hom.hom q)
    (hi ((generatorTensorTopCoordinateEquiv R C n b).injective hzt))
  have hz := congrArg (fun f : (TKᴹ C x).homology n ⟶ (TKᴹ C x).homology n => f.hom z)
    e.inv_hom_id
  have ht := congrArg (fun f : (TKᴹ C x).homology n ⟶ (TKᴹ C x).homology n => f.hom t)
    e.inv_hom_id
  change e.hom.hom (e.inv.hom z) = z at hz
  change e.hom.hom (e.inv.hom t) = t at ht
  rw [hz, ht] at h
  exact h

/-- A proved top cycle has zero native class exactly when its original coefficient is zero. -/
theorem tensorTopClass_eq_zero_iff (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) (r : C)
    (hr : ((TKᴹ C x).sc n).g.hom
      (r ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R n b)) = 0) :
    tensorTopClass R C n b x r hr = 0 ↔ r = 0 := by
  rw [← (tensorTopHomologyReader_injective R C n b x).eq_iff,
    tensorTopHomologyReader_class, map_zero]

/-- Native whole-complex maps compare original top cycle representatives. -/
theorem tensorTopHomologyReader_map (C D : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (d : Module.Basis (Fin n) R N)
    (x : M →ₗ[R] R) (y : N →ₗ[R] R) (φ : TKᴹ C x ⟶ TKᴺ D y)
    (z : (TKᴹ C x).homology n) :
    tensorTopHomologyReader R D n d y ((HomologicalComplex.homologyMap φ n).hom z) =
      generatorTensorTopCoordinateEquiv R D n d ((φ.f n).hom
        (((TKᴹ C x).iCycles n).hom
          (((TKᴹ C x).isoHomologyπ (n + 1) n (by simp)
            (liftedGeneratorTensor_top_d_zero R C n b x)).inv.hom z))) := by
  let eX := (TKᴹ C x).isoHomologyπ (n + 1) n (by simp)
    (liftedGeneratorTensor_top_d_zero R C n b x)
  let eY := (TKᴺ D y).isoHomologyπ (n + 1) n (by simp)
    (liftedGeneratorTensor_top_d_zero R D n d y)
  have hn : HomologicalComplex.homologyMap φ n ≫ eY.inv =
      eX.inv ≫ HomologicalComplex.cyclesMap φ n := by
    apply (cancel_epi ((TKᴹ C x).homologyπ n)).1
    rw [← Category.assoc, HomologicalComplex.homologyπ_naturality]
    simp only [Category.assoc, HomologicalComplex.isoHomologyπ_hom_inv_id,
      HomologicalComplex.isoHomologyπ_hom_inv_id_assoc, Category.comp_id, Category.id_comp]
  have hi : HomologicalComplex.homologyMap φ n ≫ eY.inv ≫ (TKᴺ D y).iCycles n =
      eX.inv ≫ (TKᴹ C x).iCycles n ≫ φ.f n := by
    rw [← Category.assoc, hn, Category.assoc, HomologicalComplex.cyclesMap_i]
  exact congrArg (generatorTensorTopCoordinateEquiv R D n d)
    (congrArg (fun f : (TKᴹ C x).homology n ⟶ (TKᴺ D y).X n => f.hom z) hi)

/-- A compatible generator matrix acts by its determinant on actual top homology readouts. -/
theorem tensorTopHomologyReader_generator (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (d : Module.Basis (Fin n) R N)
    (x : M →ₗ[R] R) (y : N →ₗ[R] R) (a : M →ₗ[R] N) (hxy : y.comp a = x)
    (z : (TKᴹ C x).homology n) :
    tensorTopHomologyReader R C n d y
        ((liftedGeneratorTensorHomologyMap R C x y a hxy n).hom z) =
      (LinearMap.toMatrix b d a).det • tensorTopHomologyReader R C n b x z := by
  rw [liftedGeneratorTensorHomologyMap, tensorTopHomologyReader_map]
  rw [generatorTensorTopVector_normalform R C n b
    (((TKᴹ C x).iCycles n).hom
      (((TKᴹ C x).isoHomologyπ (n + 1) n (by simp)
        (liftedGeneratorTensor_top_d_zero R C n b x)).inv.hom z))]
  rw [liftedGeneratorTensorMap_tmul, ULift.down_up, generatorTopVector_map]
  change generatorTensorTopCoordinateEquiv R C n d
    (tensorTopHomologyReader R C n b x z ⊗ₜ[R]
      ((LinearMap.toMatrix b d a).det • ULift.up (exteriorPower.ιMulti R n d))) = _
  rw [TensorProduct.tmul_smul, generatorTensorTopCoordinateEquiv_tmul]

/-- Determinants act on the original coefficients of genuinely defined top homology classes. -/
theorem tensorTopClass_generator_reader (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (d : Module.Basis (Fin n) R N)
    (x : M →ₗ[R] R) (y : N →ₗ[R] R) (a : M →ₗ[R] N) (hxy : y.comp a = x) (r : C)
    (hr : ((TKᴹ C x).sc n).g.hom
      (r ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R n b)) = 0) :
    tensorTopHomologyReader R C n d y
        ((liftedGeneratorTensorHomologyMap R C x y a hxy n).hom
          (tensorTopClass R C n b x r hr)) = (LinearMap.toMatrix b d a).det • r := by
  rw [tensorTopHomologyReader_generator, tensorTopHomologyReader_class]

/-- Every native coefficient map acts on the original top homology coefficient. -/
theorem tensorTopHomologyReader_coefficient {C D : ModuleCat.{c} R} (f : C ⟶ D)
    (n : ℕ) (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R)
    (z : (TKᴹ C x).homology n) :
    tensorTopHomologyReader R D n b x
        ((HomologicalComplex.homologyMap (liftedGeneratorTensorCoefficientMap R f x) n).hom z) =
      f.hom (tensorTopHomologyReader R C n b x z) := by
  rw [tensorTopHomologyReader_map.{u, v, v, max w h, c}]
  rw [generatorTensorTopVector_normalform R C n b
    (((TKᴹ C x).iCycles n).hom
      (((TKᴹ C x).isoHomologyπ (n + 1) n (by simp)
        (liftedGeneratorTensor_top_d_zero R C n b x)).inv.hom z))]
  rw [liftedGeneratorTensorCoefficientMap_tmul]
  change generatorTensorTopCoordinateEquiv R D n b
    (f.hom (tensorTopHomologyReader R C n b x z) ⊗ₜ[R]
      ULift.up (exteriorPower.ιMulti R n b)) = _
  exact generatorTensorTopCoordinateEquiv_tmul R D n b _

/-- The coefficient law applies to actual defined classes, including noninjective maps. -/
theorem tensorTopClass_coefficient_reader {C D : ModuleCat.{c} R} (f : C ⟶ D)
    (n : ℕ) (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) (r : C)
    (hr : ((TKᴹ C x).sc n).g.hom
      (r ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R n b)) = 0) :
    tensorTopHomologyReader R D n b x
        ((HomologicalComplex.homologyMap (liftedGeneratorTensorCoefficientMap R f x) n).hom
          (tensorTopClass R C n b x r hr)) = f.hom r := by
  rw [tensorTopHomologyReader_coefficient, tensorTopHomologyReader_class]

end KoszulComplex
