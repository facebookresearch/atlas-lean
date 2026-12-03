/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.Basic
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientAction
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Lie.OfAssociative
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum

/-!
# Exterior transport and a nontrivial coefficient boundary

The exterior objects of the one-dimensional rational Lie algebra carry a
complex whose degree-one boundary is the identity in rational coordinates.
Doubling only the degree-zero coordinate transports the value 1 to 2.

For the abelian rational Lie algebra with basis x,y, the first-coordinate
representation on rational coefficients has x acting as the identity and
y acting as zero. Its exterior coefficient boundary sends
(x∧y)⊗1 to −y⊗1.
-/

@[expose] public section
noncomputable section

open CategoryTheory ChevalleyEilenberg
open scoped TensorProduct

namespace MathlibExtTest.ChevalleyEilenbergFoundations

local instance : LieRing ℚ := LieRing.ofAssociativeRing
local instance : LieAlgebra ℚ ℚ := LieAlgebra.ofAssociativeAlgebra

section Transport

private def boundary : ∀ n : ℕ, (⋀[ℚ]^(n + 1) ℚ) →ₗ[ℚ] (⋀[ℚ]^n ℚ)
  | 0 => (exteriorPower.zeroEquiv ℚ ℚ).symm.toLinearMap.comp
      (exteriorPower.oneEquiv ℚ ℚ).toLinearMap
  | _ + 1 => 0

private lemma boundary_comp (n : ℕ) :
    (boundary n).comp (boundary (n + 1)) = 0 := by
  cases n <;> simp only [boundary, LinearMap.comp_zero]

private def K : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ChainComplex.of (chainObject ℚ ℚ)
    (fun n => ModuleCat.ofHom (boundary n))
    (fun n => by
      rw [← ModuleCat.ofHom_comp, boundary_comp, ModuleCat.ofHom_zero])

private lemma original_boundary :
    K.d 1 0 = ModuleCat.ofHom (boundary 0) := by
  exact ChainComplex.of_d (chainObject ℚ ℚ)
    (fun n => ModuleCat.ofHom (boundary n)) 0

private def coordinates : ∀ n : ℕ, K.X n ≅ chainObject ℚ ℚ n
  | 0 => (LinearEquiv.smulOfNeZero (K := ℚ) (M := ⋀[ℚ]^0 ℚ)
      (2 : ℚ) (by norm_num)).toModuleIso
  | n + 1 => Iso.refl (chainObject ℚ ℚ (n + 1))

private def unitWord : ⋀[ℚ]^1 ℚ :=
  exteriorPower.ιMulti ℚ 1 (fun _ => (1 : ℚ))

private lemma original_value :
    exteriorPower.zeroEquiv ℚ ℚ (boundary 0 unitWord) = (1 : ℚ) := by
  change exteriorPower.zeroEquiv ℚ ℚ
    ((exteriorPower.zeroEquiv ℚ ℚ).symm
      (exteriorPower.oneEquiv ℚ ℚ unitWord)) = 1
  rw [LinearEquiv.apply_symm_apply]
  exact exteriorPower.oneEquiv_ιMulti (R := ℚ) (M := ℚ) (fun _ => (1 : ℚ))

example :
    exteriorPower.zeroEquiv ℚ ℚ
      ((ChainData.ofComplex ℚ ℚ K coordinates).d 0 unitWord) = (2 : ℚ) := by
  change exteriorPower.zeroEquiv ℚ ℚ
    ((coordinates 0).hom.hom
      ((K.d 1 0).hom ((coordinates 1).inv.hom unitWord))) = 2
  rw [original_boundary]
  change exteriorPower.zeroEquiv ℚ ℚ ((2 : ℚ) • boundary 0 unitWord) = 2
  rw [map_smul, original_value]
  norm_num

end Transport

section CoefficientAction

private abbrev L := ℚ × ℚ
private instance : LieRing L := LieRing.ofAssociativeRing
private instance : LieAlgebra ℚ L := LieAlgebra.ofAssociativeAlgebra
local instance : LieRing (Module.End ℚ ℚ) := LieRing.ofAssociativeRing

private def representation : L →ₗ⁅ℚ⁆ Module.End ℚ ℚ :=
  ((Algebra.lsmul ℚ ℚ ℚ).comp (AlgHom.fst ℚ ℚ ℚ)).toLieHom

private instance : LieRingModule L ℚ := LieRingModule.compLieHom ℚ representation
private instance : LieModule ℚ L ℚ := LieModule.compLieHom ℚ representation

private def x : L := (1, 0)
private def y : L := (0, 1)
private def inputs : Fin 2 → L := ![x, y]
private def oneWord (v : L) : ⋀[ℚ]^1 L :=
  exteriorPower.ιMulti ℚ 1 (fun _ => v)

private lemma action_x : ⁅x, (1 : ℚ)⁆ = (1 : ℚ) := by
  change (1 : ℚ) * 1 = 1
  norm_num

private lemma action_y : ⁅y, (1 : ℚ)⁆ = (0 : ℚ) := by
  change (0 : ℚ) * 1 = 0
  norm_num

example :
    coefficientActionBoundary ℚ L ℚ 1
      (exteriorPower.ιMulti ℚ 2 inputs ⊗ₜ[ℚ] (1 : ℚ)) =
        -(oneWord y ⊗ₜ[ℚ] (1 : ℚ)) := by
  have h0 : inputs ∘ (0 : Fin 2).succAbove = (fun _ : Fin 1 => y) := by
    funext i
    fin_cases i
    rfl
  have h1 : inputs ∘ (1 : Fin 2).succAbove = (fun _ : Fin 1 => x) := by
    funext i
    fin_cases i
    rfl
  rw [coefficientActionBoundary_apply_ιMulti_tmul, Fin.sum_univ_two, h0, h1]
  change (-1 : ℚ) ^ 1 • (oneWord y ⊗ₜ[ℚ] ⁅x, (1 : ℚ)⁆) +
    (-1 : ℚ) ^ 2 • (oneWord x ⊗ₜ[ℚ] ⁅y, (1 : ℚ)⁆) =
      -(oneWord y ⊗ₜ[ℚ] (1 : ℚ))
  rw [action_x, action_y, TensorProduct.tmul_zero, smul_zero, add_zero, pow_one]
  exact neg_one_smul ℚ (oneWord y ⊗ₜ[ℚ] (1 : ℚ))

end CoefficientAction

end MathlibExtTest.ChevalleyEilenbergFoundations
