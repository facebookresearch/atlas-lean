/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Differential.ElementaryExtension
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.FinCases

/-! Constants, elementary generators, elementary extensions and elementary antiderivatives in
examples. -/

open scoped Differential
open Differential Polynomial IntermediateField

namespace ElementaryExtensionTest

section General

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Differential F] [Differential E]
  [DifferentialAlgebra F E]

/-- In characteristic `0`, `1 / 2` is a constant. -/
example [CharZero F] : (1 / 2 : F) ∈ constants F := by
  convert range_algebraMap_rat_le_constants F (RingHom.mem_fieldRange_self _ (1 / 2 : ℚ)) using 1
  simp

/-- A logarithm `θ` of a nonzero `u ∈ K`, with `θ′ = u′ / u`, is an elementary generator over
`K`. -/
example (K : IntermediateField F E) {u θ : E} (hu : u ∈ K) (hu0 : u ≠ 0) (h : θ′ = u′ / u) :
    IsElementaryGenerator K θ :=
  Or.inr (Or.inl ⟨u, hu, hu0, h⟩)

/-- An exponential `θ ≠ 0` of `u ∈ K`, with `θ′ = θ * u′`, is an elementary generator over `K`. -/
example (K : IntermediateField F E) {u θ : E} (hu : u ∈ K) (hθ : θ ≠ 0) (h : θ′ = θ * u′) :
    IsElementaryGenerator K θ :=
  Or.inr (Or.inr ⟨u, hu, hθ, h⟩)

/-- A derivative `g′` has an elementary antiderivative. -/
example (g : F) : HasElementaryAntiderivative g′ := hasElementaryAntiderivative_deriv g

end General

section Rat

/-- `ℚ` with the zero derivation. -/
local instance : Differential ℚ := ⟨0⟩

/-- With the zero derivation every rational number is a constant. -/
example : constants ℚ = ⊤ := by
  ext q
  simp only [mem_constants, Subfield.mem_top, iff_true]
  rfl

/-- `X ^ 2 + 1` is irreducible over `ℚ`. -/
theorem irreducible_X_sq_add_one : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  have hm : (X ^ 2 + 1 : ℚ[X]).Monic := by monicity!
  have hd : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hd]) (by rw [hd]; norm_num),
    roots_eq_zero_iff_not_isRoot hm.ne_zero]
  intro q hq
  have : q ^ 2 + 1 = 0 := by simpa using hq
  nlinarith [sq_nonneg q]

instance : Fact (Irreducible (X ^ 2 + 1 : ℚ[X])) := ⟨irreducible_X_sq_add_one⟩

instance : Fact (X ^ 2 + 1 : ℚ[X]).Monic := ⟨by monicity!⟩

/-- The field `ℚ(i) = ℚ[X]/(X ^ 2 + 1)`, with the derivation extending the zero derivation. -/
abbrev Qi := AdjoinRoot (X ^ 2 + 1 : ℚ[X])

instance : FiniteDimensional ℚ Qi := (Fact.out : (X ^ 2 + 1 : ℚ[X]).Monic).finite_adjoinRoot

/-- `ℚ(i)`, finite-dimensional over `ℚ`, is an elementary extension of `ℚ`. -/
example : IsElementaryExtension ℚ Qi := isElementaryExtension_of_finiteDimensional

/-- The derivation of `ℚ(i)` extending the zero derivation of `ℚ` is zero: a finite extension
carries only one derivation extending that of the base field. -/
theorem deriv_eq_zero (x : Qi) : x′ = 0 := by
  let U := uniqueDifferentialAlgebraFiniteDimensional (F := ℚ) (K := Qi)
  have hd0 : @DifferentialAlgebra ℚ Qi _ _ _ _ ⟨0⟩ :=
    @DifferentialAlgebra.mk ℚ Qi _ _ _ _ ⟨0⟩ fun a => by
      change (0 : Derivation ℤ Qi Qi) (algebraMap ℚ Qi a) =
        algebraMap ℚ Qi ((0 : Derivation ℤ ℚ ℚ) a)
      simp
  have h : (⟨inferInstance, inferInstance⟩ : {_a : Differential Qi // DifferentialAlgebra ℚ Qi}) =
      ⟨⟨0⟩, hd0⟩ := Subsingleton.elim _ _
  have h' : (inferInstance : Differential Qi).deriv x = (⟨0⟩ : Differential Qi).deriv x :=
    congrArg (fun w : {_a : Differential Qi // DifferentialAlgebra ℚ Qi} => w.1.deriv x) h
  rw [h']
  rfl

/-- `ℚ(i)` is an elementary extension of `ℚ` by the tower `ℚ ⊆ ℚ(i)`, which adjoins the
algebraic element `i`. -/
example : IsElementaryExtension ℚ Qi := by
  refine ⟨1, ![⊥, ⊤], rfl, rfl, fun j x _ => ?_, fun j => ⟨AdjoinRoot.root _, ?_, ?_⟩⟩
  · rw [deriv_eq_zero]
    exact zero_mem _
  · fin_cases j
    exact Or.inl ((IsAlgebraic.of_finite ℚ (AdjoinRoot.root (X ^ 2 + 1 : ℚ[X]))).tower_top _)
  · fin_cases j
    change (⊤ : IntermediateField ℚ Qi) = ⊥ ⊔ ℚ⟮AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])⟯
    rw [bot_sup_eq, adjoin_root_eq_top]

/-- So `i` is a constant of `ℚ(i)` outside `ℚ`: `ℚ(i)` does not have the constants of `ℚ`. -/
example : (constants ℚ).map (algebraMap ℚ Qi) ≠ constants Qi := by
  rw [Ne, map_constants_eq_iff_containConstants]
  intro h
  obtain ⟨q, hq⟩ := mem_range_of_deriv_eq_zero ℚ (deriv_eq_zero (AdjoinRoot.root _))
  have hroot : AdjoinRoot.root (X ^ 2 + 1 : ℚ[X]) ^ 2 + 1 = 0 := by
    have h := AdjoinRoot.mk_self (f := (X ^ 2 + 1 : ℚ[X]))
    rwa [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  rw [← hq] at hroot
  have hq0 : q ^ 2 + 1 = 0 := by
    apply (algebraMap ℚ Qi).injective
    rw [map_add, map_pow, map_one, map_zero]
    exact hroot
  nlinarith [sq_nonneg q]

end Rat

end ElementaryExtensionTest
