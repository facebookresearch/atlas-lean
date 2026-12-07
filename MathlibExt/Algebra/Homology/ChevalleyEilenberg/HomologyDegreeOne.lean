/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoalgebraNaturality
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Native degree-one CE homology classes under Lie maps

The canonical degree-one CE differential is zero. The native exterior
degree-one equivalence, cycles isomorphism and homology projection
therefore define a surjective linear class map from the Lie algebra to
its actual CE homology in degree one. The degree-two boundary is minus
the bracket, so these classes annihilate Lie brackets. Native homology
maps of Lie maps commute with this class map.

These degree-one statements need no projectivity, flatness or tensor
comparison hypotheses.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ChevalleyEilenberg.HomologyOne

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
local notation "C" => (canonicalChainData R L).complex

/-- The actual degree-one exterior generator is the native exterior-power equivalence inverse. -/
def generator : L →ₗ[R] chainObject R L 1 := (exteriorPower.oneEquiv R L).symm.toLinearMap

/-- Its value is the native one-entry decomposable wedge. -/
theorem generator_eq_ιMulti (x : L) :
    generator R L x = exteriorPower.ιMulti R 1 (fun _ => x) := by
  apply (exteriorPower.oneEquiv R L).injective
  rw [exteriorPower.oneEquiv_ιMulti]
  exact (exteriorPower.oneEquiv R L).apply_symm_apply x

/-- The actual exterior-algebra value of the degree-one generator is the canonical insertion. -/
@[simp] theorem generator_coe (x : L) :
    (generator R L x : ExteriorAlgebra R L) = ExteriorAlgebra.ι R x := by
  rw [generator_eq_ιMulti, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]

/-- The canonical CE degree-one differential is zero over every commutative ground ring. -/
theorem differential_zero : differential R L 0 = 0 := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change differential R L 0 (exteriorPower.ιMulti R 1 v) = 0
  apply Subtype.ext
  rw [differential_coe, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    boundary_ι]

/-- The actual canonical chain differential from degree one to zero is zero. -/
theorem complex_d_one_zero : C.d 1 0 = 0 := by
  rw [ChainData.complex_d_succ]
  change ModuleCat.ofHom (differential R L 0) = 0
  rw [differential_zero]
  rfl

/-- The native class projection from the actual degree-one exterior object. -/
def projection : chainObject R L 1 ⟶ C.homology 1 :=
  (C.iCyclesIso 1 0 rfl (complex_d_one_zero R L)).inv ≫ C.homologyπ 1

/-- The projection recovers the native homology projection on actual cycles. -/
@[reassoc (attr := simp)] theorem iCycles_projection :
    C.iCycles 1 ≫ projection R L = C.homologyπ 1 := by
  simp only [projection, ← Category.assoc, HomologicalComplex.iCyclesIso_hom_inv_id,
    Category.id_comp]

/-- The actual degree-two boundary is annihilated by the degree-one class projection. -/
@[reassoc (attr := simp)] theorem d_two_projection : C.d 2 1 ≫ projection R L = 0 := by
  rw [← C.toCycles_i 2 1, Category.assoc, iCycles_projection,
    C.toCycles_comp_homologyπ 2 1]

/-- The actual linear map from Lie generators to native CE homology in degree one. -/
def classMap : L →ₗ[R] C.homology 1 := (projection R L).hom.comp (generator R L)

/-- The class of a Lie algebra element in native CE homology. -/
abbrev classOf (x : L) : C.homology 1 := classMap R L x

/-- Every degree-one CE homology class has an actual Lie-generator representative. -/
theorem classMap_surjective : Function.Surjective (classMap R L) := by
  have hπ := (ModuleCat.epi_iff_surjective (C.homologyπ 1)).mp inferInstance
  change Function.Surjective (fun x : L => C.homologyπ 1
    ((C.iCyclesIso 1 0 rfl (complex_d_one_zero R L)).inv (generator R L x)))
  exact hπ.comp
    ((C.iCyclesIso 1 0 rfl (complex_d_one_zero R L)).toLinearEquiv.symm.surjective.comp
      (exteriorPower.oneEquiv R L).symm.surjective)

/-- The degree-two differential of an actual two-entry wedge is minus the bracket generator. -/
theorem differential_two_ιMulti (x y : L) :
    differential R L 1 (exteriorPower.ιMulti R 2 ![x, y]) = -generator R L ⁅x, y⁆ := by
  apply Subtype.ext
  rw [differential_coe, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [boundary_ι_mul_ι]
  simp only [Submodule.coe_neg, generator_coe]

/-- Native degree-one CE homology classes annihilate every Lie bracket. -/
@[simp] theorem classOf_lie (x y : L) : classOf R L ⁅x, y⁆ = 0 := by
  have h := congrArg (fun f => f (exteriorPower.ιMulti R 2 ![x, y]))
    (d_two_projection R L)
  rw [ChainData.complex_d_succ] at h
  change projection R L (differential R L 1 (exteriorPower.ιMulti R 2 ![x, y])) = 0 at h
  rw [differential_two_ιMulti, map_neg] at h
  exact neg_eq_zero.mp h

section LieMaps

variable {L L' : Type v} [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- The actual exterior Lie-map chain map sends the degree-one generator to its mapped generator. -/
theorem nativeMap_generator (f : L →ₗ⁅R⁆ L') (x : L) :
    (nativeComplexMap R L f).f 1 (generator R L x) = generator R L' (f x) := by
  rw [generator_eq_ιMulti, generator_eq_ιMulti]
  exact nativeComplexMap_f_ιMulti R L f 1 (fun _ => x)

/-- Native degree-one class projections commute with the actual homology maps of Lie maps. -/
@[reassoc] theorem projection_naturality (f : L →ₗ⁅R⁆ L') :
    projection R L ≫ HomologicalComplex.homologyMap (nativeComplexMap R L f) 1 =
      (nativeComplexMap R L f).f 1 ≫ projection R L' := by
  letI : IsIso ((canonicalChainData R L).complex.iCycles 1) :=
    (canonicalChainData R L).complex.isIso_iCycles 1 0 rfl (complex_d_one_zero R L)
  apply (cancel_epi ((canonicalChainData R L).complex.iCycles 1)).mp
  rw [iCycles_projection_assoc, HomologicalComplex.homologyπ_naturality,
    ← HomologicalComplex.cyclesMap_i_assoc, iCycles_projection]

/-- Lie maps act on actual native homology classes by their action on the Lie generators. -/
@[simp] theorem classOf_naturality (f : L →ₗ⁅R⁆ L') (x : L) :
    HomologicalComplex.homologyMap (nativeComplexMap R L f) 1 (classOf R L x) =
      classOf R L' (f x) := by
  have h := congrArg (fun g => g (generator R L x)) (projection_naturality R f)
  simpa only [classOf, classMap, LinearMap.comp_apply, nativeMap_generator] using h

/-- The linear class maps obey the same naturality equation before choosing representatives. -/
theorem classMap_naturality (f : L →ₗ⁅R⁆ L') :
    (HomologicalComplex.homologyMap (nativeComplexMap R L f) 1).hom.comp (classMap R L) =
      (classMap R L').comp f.toLinearMap := by
  ext x
  exact classOf_naturality R f x

end LieMaps

end ChevalleyEilenberg.HomologyOne
