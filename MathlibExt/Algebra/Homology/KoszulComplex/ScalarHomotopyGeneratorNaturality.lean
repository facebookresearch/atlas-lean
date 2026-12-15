/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.GeneratorTensorHomology
public import MathlibExt.Algebra.Homology.KoszulComplexAnnihilation

/-!
# Actual generator naturality of the existing scalar null-homotopy

The native Koszul scalar homotopy comes from left exterior multiplication. Transporting
its scalar endpoint does not change its degreewise data. The existing wedge naturality
therefore compares the same mapped homotopies under an actual compatible generator map.
For a vector evaluating to one these are the original unit-witness contractions. Native
homotopy composition is reused; no scalar homotopy or composition factory is duplicated.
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

private theorem transportedHomotopy_hom {C : Type*} [Category C] [Preadditive C]
    {K L : ChainComplex C ℕ} {f f' g : K ⟶ L} (h : Homotopy f g) (hf : f = f')
    (i j : ℕ) : ((hf ▸ h : Homotopy f' g).hom i j) = h.hom i j := by
  cases hf
  rfl

/-- Scalar endpoint transport keeps the actual native left-wedge homotopy components. -/
theorem smulIdHomotopyZero_hom_of_rel (x : M →ₗ[R] R) (v : M) (i j : ℕ)
    (hij : (ComplexShape.down ℕ).Rel j i) :
    (smulIdHomotopyZero R M x v).hom i j = wedgeLeftHomotopyComponent R M x v i j hij := by
  rw [smulIdHomotopyZero, transportedHomotopy_hom]
  change (dite ((ComplexShape.down ℕ).Rel j i)
    (wedgeLeftHomotopyComponent R M x v i j) (fun _ => 0)) = _
  rw [dif_pos hij]

local notation "Uᴹ" => ModuleCat.uliftFunctor.{max u v w h, max u v} R
local notation "Uᴺ" => ModuleCat.uliftFunctor.{max u v w h, max u w} R
local notation "T" C => (ModuleCat.tensorBifunctorAt.{u, c, max u v w h} R).obj C

/-- Actual compatible generators carry the existing mapped scalar homotopy to the target vector. -/
@[reassoc]
theorem mappedScalarHomotopy_generator_naturality (C : ModuleCat.{c} R)
    (x : M →ₗ[R] R) (y : N →ₗ[R] R) (a : M →ₗ[R] N) (hxy : y.comp a = x)
    (v : M) (i j : ℕ) :
    (Uᴹ ⋙ T C).map ((smulIdHomotopyZero R M x v).hom i j) ≫
        (liftedGeneratorTensorMap R C x y a hxy).f j =
      (liftedGeneratorTensorMap R C x y a hxy).f i ≫
        (Uᴺ ⋙ T C).map ((smulIdHomotopyZero R N y (a v)).hom i j) := by
  by_cases hij : (ComplexShape.down ℕ).Rel j i
  · have hj : j = i + 1 := by simpa only [ComplexShape.down_Rel] using hij.symm
    subst j
    rw [smulIdHomotopyZero_hom_of_rel R x v i (i + 1) hij,
      smulIdHomotopyZero_hom_of_rel R y (a v) i (i + 1) hij]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro r
    apply LinearMap.ext
    intro z
    change r ⊗ₜ[R] ULift.up
      (exteriorPower.map (i + 1) a (exteriorPower.wedgeLeft R M v i z.down)) =
        r ⊗ₜ[R] ULift.up
          (exteriorPower.wedgeLeft R N (a v) i (exteriorPower.map i a z.down))
    exact congrArg (fun t => r ⊗ₜ[R] ULift.up t)
      (LinearMap.congr_fun (exteriorPower.map_comp_wedgeLeft R M a v i) z.down)
  · rw [(smulIdHomotopyZero R M x v).zero i j hij,
      (smulIdHomotopyZero R N y (a v)).zero i j hij,
      Functor.map_zero, Functor.map_zero, Category.zero_comp, Category.comp_zero]

/-- Native postcomposition and precomposition have the same actual degreewise homotopy data. -/
theorem mappedScalarHomotopy_composition_components (C : ModuleCat.{c} R)
    (x : M →ₗ[R] R) (y : N →ₗ[R] R) (a : M →ₗ[R] N) (hxy : y.comp a = x)
    (v : M) (i j : ℕ) :
    (((Uᴹ ⋙ T C).mapHomotopy (smulIdHomotopyZero R M x v)).compRight
        (liftedGeneratorTensorMap R C x y a hxy)).hom i j =
      (((Uᴺ ⋙ T C).mapHomotopy (smulIdHomotopyZero R N y (a v))).compLeft
        (liftedGeneratorTensorMap R C x y a hxy)).hom i j :=
  mappedScalarHomotopy_generator_naturality R C x y a hxy v i j

/-- A compatible actual generator map sends an original unit vector
to an actual target unit vector. -/
theorem compatibleGenerator_unitVector (x : M →ₗ[R] R) (y : N →ₗ[R] R)
    (a : M →ₗ[R] N) (hxy : y.comp a = x) (v : M) (hv : x v = 1) : y (a v) = 1 := by
  exact (LinearMap.congr_fun hxy v).trans hv

end KoszulComplex
