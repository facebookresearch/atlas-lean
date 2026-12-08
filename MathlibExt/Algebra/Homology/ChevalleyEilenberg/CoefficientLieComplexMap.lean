/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientLieDifferentialNaturality

/-!
# Coefficient chain maps under Lie morphisms

A Lie morphism and an equivariant linear coefficient map induce a chain map between
Chevalley–Eilenberg coefficient complexes. In degree n, its component is the n-th exterior power
of the Lie morphism tensored with the coefficient map. The construction preserves identities and
composition. With the identity Lie morphism, it agrees with the coefficient chain map for a
fixed Lie algebra.

The Lie algebras share one universe, and the coefficient modules share another. The underlying
linear naturality statements allow independent carrier universes.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace ChevalleyEilenberg.CoefficientLieMap

variable (R : Type u) [CommRing R]
variable {L L' L'' : Type v}
  [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
  [LieRing L''] [LieAlgebra R L'']
variable {M N P : Type w}
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L' N] [LieModule R L' N]
  [AddCommGroup P] [Module R P] [LieRingModule L'' P] [LieModule R L'' P]
variable (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
variable (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆)

/-- The coefficient chain map induced by a Lie morphism and an equivariant coefficient map. -/
def complexMap : coefficientComplex R L M ⟶ coefficientComplex R L' N :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (degreeMap R f g n)) (fun n => by
    simp only [coefficientComplex_d_succ]
    exact congrArg ModuleCat.ofHom (differential_naturality R f g h n).symm)

/-- The degree-n component is the exterior power map tensored with the coefficient map. -/
@[simp] theorem complexMap_f (n : ℕ) :
    (complexMap R f g h).f n = ModuleCat.ofHom (degreeMap R f g n) := rfl

/-- The chain map applies the Lie morphism to each exterior factor and the coefficient map to the
coefficient.
-/
theorem complexMap_f_ιMulti_tmul (n : ℕ) (v : Fin n → L) (m : M) :
    (complexMap R f g h).f n (exteriorPower.ιMulti R n v ⊗ₜ[R] m) =
      exteriorPower.ιMulti R n (f ∘ v) ⊗ₜ[R] g m := by
  rw [complexMap_f, degreeMap_tmul, exteriorPower.map_apply_ιMulti]

/-- Identity Lie and coefficient maps induce the identity coefficient chain map. -/
@[simp] theorem complexMap_id :
    complexMap R (LieHom.id : L →ₗ⁅R⁆ L) (LinearMap.id : M →ₗ[R] M) (fun _ _ => rfl) =
      𝟙 (coefficientComplex R L M) := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [complexMap_f, degreeMap_id]
  rfl

/-- Coefficient chain maps preserve composition of equivariant Lie and coefficient maps. -/
theorem complexMap_comp (f' : L' →ₗ⁅R⁆ L'') (g' : N →ₗ[R] P)
    (h' : ∀ x m, g' ⁅x, m⁆ = ⁅f' x, g' m⁆) :
    complexMap R f g h ≫ complexMap R f' g' h' =
      complexMap R (f'.comp f) (g'.comp g) (fun x m => by
        change g' (g ⁅x, m⁆) = ⁅f' (f x), g' (g m)⁆
        rw [h, h']) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact degreeMap_comp R f g f' g' n

section CoefficientSpecialization

variable {N' : Type w} [AddCommGroup N'] [Module R N']
  [LieRingModule L N'] [LieModule R L N']

/-- The identity Lie morphism recovers the coefficient chain map for a fixed Lie algebra. -/
theorem complexMap_eq_coefficientComplexMap (g : M →ₗ⁅R,L⁆ N') :
    complexMap R (LieHom.id : L →ₗ⁅R⁆ L) g.toLinearMap (fun x m => g.map_lie x m) =
      coefficientComplexMap R L M g := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [complexMap_f]
  change ModuleCat.ofHom (TensorProduct.map (exteriorPower.map n (LinearMap.id : L →ₗ[R] L))
    g.toLinearMap) = ModuleCat.ofHom (g.toLinearMap.lTensor (⋀[R]^n L))
  rw [exteriorPower.map_id]
  rfl

end CoefficientSpecialization

end ChevalleyEilenberg.CoefficientLieMap
