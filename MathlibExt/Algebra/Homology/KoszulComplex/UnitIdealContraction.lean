/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.TopGeneratorJointKernel
public import MathlibExt.Algebra.Homology.KoszulComplexHomologyZero
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Unit ideals and the actual coefficient-tensor Koszul contraction

The existing scalar null-homotopy supplies an identity-to-zero homotopy exactly when
the range ideal of the functional is the unit ideal. The converse uses the original
degree-zero homology/quotient comparison. An actual vector evaluating to one transports
that same homotopy through the native lift and tensor functor for every coefficient
module. Its degreewise maps are natural for arbitrary coefficient maps. No finite-free,
flatness, Noetherian, or assumed contraction hypothesis is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct

namespace KoszulComplex

universe u v w h c

variable (R : Type u) [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

local notation "U" => ModuleCat.uliftFunctor.{max u v w h, max u v} R
local notation "K" x => (U.mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex R M x)
local notation "T" C => (ModuleCat.tensorBifunctorAt.{u, c, max u v w h} R).obj C
local notation "TK" C x => ((T C).mapHomologicalComplex (ComplexShape.down ℕ)).obj (K x)

/-- The actual range ideal is the unit ideal exactly when an original vector evaluates to one. -/
theorem ideal_eq_top_iff_exists_unitVector (x : M →ₗ[R] R) :
    ideal R M x = ⊤ ↔ ∃ v, x v = 1 := by
  constructor
  · intro h
    have h1 : (1 : R) ∈ ideal R M x := by rw [h]; exact Submodule.mem_top
    exact h1
  · rintro ⟨v, hv⟩
    apply top_unique
    intro r hr
    change ∃ m, x m = r
    refine ⟨r • v, ?_⟩
    rw [map_smul, hv, smul_eq_mul, mul_one]

/-- The original Koszul complex is contractible exactly when its range ideal is the unit ideal. -/
theorem nonempty_contraction_iff_ideal_eq_top (x : M →ₗ[R] R) :
    Nonempty (Homotopy (𝟙 (complex R M x)) 0) ↔ ideal R M x = ⊤ := by
  constructor
  · rintro ⟨h⟩
    have hi := h.homologyMap_eq 0
    rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at hi
    let e := homologyZeroLinearEquivQuotient R M x
    have hz := congrArg (fun f : (complex R M x).homology 0 ⟶
      (complex R M x).homology 0 => f.hom (e.symm 1)) hi
    change e.symm 1 = 0 at hz
    have hq : (1 : R ⧸ ideal R M x) = 0 := by
      simpa only [LinearEquiv.apply_symm_apply, map_zero] using congrArg e hz
    exact Ideal.Quotient.zero_eq_one_iff.mp hq.symm
  · intro h
    obtain ⟨v, hv⟩ := (ideal_eq_top_iff_exists_unitVector R x).mp h
    exact ⟨by simpa only [hv, one_smul] using smulIdHomotopyZero R M x v⟩

/-- An actual unit vector gives the same native mapped contracting homotopy
for every coefficient. -/
def unitGeneratorTensorContraction (C : ModuleCat.{c} R) (x : M →ₗ[R] R)
    (v : M) (hv : x v = 1) : Homotopy (𝟙 (TK C x)) 0 := by
  let h0 : Homotopy (𝟙 (complex R M x)) 0 :=
    by simpa only [hv, one_smul] using smulIdHomotopyZero R M x v
  let F := U ⋙ T C
  exact
    { hom := fun i j => F.map (h0.hom i j)
      zero := fun i j hij => (F.mapHomotopy h0).zero i j hij
      comm := fun i => by
        simpa only [Functor.map_id, Functor.map_zero] using (F.mapHomotopy h0).comm i }

/-- The contracting homotopy keeps the original native homotopy's mapped degreewise data. -/
theorem unitGeneratorTensorContraction_hom (C : ModuleCat.{c} R) (x : M →ₗ[R] R)
    (v : M) (hv : x v = 1) (i j : ℕ) :
    (unitGeneratorTensorContraction R C x v hv).hom i j =
      (U ⋙ T C).map
        ((show Homotopy (𝟙 (complex R M x)) 0 from
          by simpa only [hv, one_smul] using smulIdHomotopyZero R M x v).hom i j) := rfl

/-- Arbitrary actual coefficient maps commute with the same contracting degreewise maps. -/
@[reassoc]
theorem unitGeneratorTensorContraction_coefficient {C D : ModuleCat.{c} R} (f : C ⟶ D)
    (x : M →ₗ[R] R) (v : M) (hv : x v = 1) (i j : ℕ) :
    (unitGeneratorTensorContraction R C x v hv).hom i j ≫
        (liftedGeneratorTensorCoefficientMap R f x).f j =
      (liftedGeneratorTensorCoefficientMap R f x).f i ≫
        (unitGeneratorTensorContraction R D x v hv).hom i j := by
  let h0 : Homotopy (𝟙 (complex R M x)) 0 :=
    by simpa only [hv, one_smul] using smulIdHomotopyZero R M x v
  exact ((ModuleCat.tensorBifunctorAt.{u, c, max u v w h} R).map f).naturality
    (U.map (h0.hom i j))

/-- Every degree of the actual arbitrary-coefficient tensor model vanishes for a unit vector. -/
theorem unitGeneratorTensor_homology_eq_zero (C : ModuleCat.{c} R) (x : M →ₗ[R] R)
    (v : M) (hv : x v = 1) (j : ℕ) (z : (TK C x).homology j) : z = 0 := by
  simpa only [hv, one_smul] using
    liftedGeneratorTensor_coefficient_smul_homology_eq_zero R C x v j z

/-- The actual tensor model is zero in the native homotopy category, with no exactness premise. -/
theorem unitGeneratorTensor_isZero_homotopyCategory (C : ModuleCat.{c} R)
    (x : M →ₗ[R] R) (v : M) (hv : x v = 1) :
    IsZero ((HomotopyCategory.quotient _ (ComplexShape.down ℕ)).obj (TK C x)) :=
  (HomotopyCategory.isZero_quotient_obj_iff _).mpr
    ⟨unitGeneratorTensorContraction R C x v hv⟩

end KoszulComplex
