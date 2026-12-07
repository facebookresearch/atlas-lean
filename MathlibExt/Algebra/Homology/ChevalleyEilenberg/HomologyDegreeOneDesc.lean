/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyDegreeOne

/-!
# The universal bracket-annihilating map on native CE homology

The actual degree-one CE class projection is a categorical cokernel of
the degree-two differential. Consequently every linear map from the Lie
algebra that annihilates brackets descends uniquely to its actual native
degree-one homology. Lie-map naturality of this descent follows from
the native class-map naturality and surjectivity.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ChevalleyEilenberg.HomologyOne

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
local notation "MC" => ModuleCat.{max u v} R
local notation "C" => (canonicalChainData R L).complex

/-- The actual degree-one projection is the native categorical cokernel of the degree-two boundary. -/
def projectionIsCokernel :
    IsColimit (CokernelCofork.ofπ (projection R L) (d_two_projection R L)) := by
  letI : IsIso (C.iCycles 1) := C.isIso_iCycles 1 0 rfl (complex_d_one_zero R L)
  letI : Epi (projection R L) := by unfold projection; infer_instance
  apply CokernelCofork.IsColimit.ofπ'
  intro M f hf
  let h := C.homologyIsCokernel 2 1 rfl
  let k := CokernelCofork.IsColimit.desc' h (C.iCycles 1 ≫ f) (by
    rw [← Category.assoc, C.toCycles_i, hf])
  refine ⟨k.1, ?_⟩
  apply (cancel_epi (C.iCycles 1)).mp
  rw [iCycles_projection_assoc]
  exact k.2

private theorem differential_comp_bracketAnn (M : MC) (f : L →ₗ[R] M)
    (hf : ∀ x y : L, f ⁅x, y⁆ = 0) :
    C.d 2 1 ≫ ModuleCat.ofHom (f.comp (exteriorPower.oneEquiv R L).toLinearMap) = 0 := by
  rw [ChainData.complex_d_succ]
  apply ModuleCat.hom_ext
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change f (exteriorPower.oneEquiv R L
    (differential R L 1 (exteriorPower.ιMulti R 2 v))) = 0
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, differential_two_ιMulti, map_neg, map_neg]
  simp only [generator, LinearEquiv.apply_symm_apply, hf, neg_zero]

/-- Every bracket-annihilating linear map descends through the actual native CE degree-one cokernel. -/
def desc (M : MC) (f : L →ₗ[R] M) (hf : ∀ x y : L, f ⁅x, y⁆ = 0) :
    C.homology 1 ⟶ M :=
  (CokernelCofork.IsColimit.desc' (projectionIsCokernel R L)
    (ModuleCat.ofHom (f.comp (exteriorPower.oneEquiv R L).toLinearMap))
    (differential_comp_bracketAnn R L M f hf)).1

/-- The descent has the prescribed actual value on every Lie-generator homology class. -/
@[simp] theorem desc_classOf (M : MC) (f : L →ₗ[R] M)
    (hf : ∀ x y : L, f ⁅x, y⁆ = 0) (x : L) :
    desc R L M f hf (classOf R L x) = f x := by
  have h := (CokernelCofork.IsColimit.desc' (projectionIsCokernel R L)
    (ModuleCat.ofHom (f.comp (exteriorPower.oneEquiv R L).toLinearMap))
    (differential_comp_bracketAnn R L M f hf)).2
  have hx := congrArg (fun g => g (generator R L x)) h
  simpa only [desc, classOf, classMap, generator, LinearMap.comp_apply,
    LinearEquiv.apply_symm_apply] using hx

/-- The descended morphism is uniquely determined by its actual Lie-generator class values. -/
theorem desc_unique (M : MC) (f : L →ₗ[R] M) (hf : ∀ x y : L, f ⁅x, y⁆ = 0)
    (g : C.homology 1 ⟶ M) (hg : ∀ x : L, g (classOf R L x) = f x) :
    g = desc R L M f hf := by
  apply ModuleCat.hom_ext
  ext z
  obtain ⟨x, rfl⟩ := classMap_surjective R L z
  rw [hg, desc_classOf]

section LieMaps

variable {L L' : Type v} [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- Native degree-one CE homology maps are determined by their actual Lie-generator values. -/
theorem homologyMap_ext (f g : (canonicalChainData R L).complex.homology 1 ⟶
    (canonicalChainData R L').complex.homology 1)
    (h : ∀ x : L, f (classOf R L x) = g (classOf R L x)) : f = g := by
  apply ModuleCat.hom_ext
  ext z
  obtain ⟨x, rfl⟩ := classMap_surjective R L z
  exact h x

/-- Lie-map naturality holds for the universal bracket-annihilating descent. -/
theorem desc_naturality (e : L →ₗ⁅R⁆ L') (M : MC) (f : L' →ₗ[R] M)
    (hf : ∀ x y : L', f ⁅x, y⁆ = 0) :
    HomologicalComplex.homologyMap (nativeComplexMap R L e) 1 ≫ desc R L' M f hf =
      desc R L M (f.comp e.toLinearMap) (fun x y => by
        rw [LinearMap.comp_apply, LieHom.map_lie, hf]) := by
  apply ModuleCat.hom_ext
  ext z
  obtain ⟨x, rfl⟩ := classMap_surjective R L z
  change desc R L' M f hf
    (HomologicalComplex.homologyMap (nativeComplexMap R L e) 1 (classOf R L x)) = _
  rw [classOf_naturality, desc_classOf, desc_classOf]
  rfl

end LieMaps

end ChevalleyEilenberg.HomologyOne
