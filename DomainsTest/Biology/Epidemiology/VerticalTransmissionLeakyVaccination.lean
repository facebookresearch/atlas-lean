/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the reproduction number with vertical transmission and leaky vaccination

Concrete checks of the definitions of
`Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination` at three parameter sets with
eleven distinct values each (`p₀` without transmission, `p₁` with `R₀ > 1`, `p₂` with `R₀ < 1`):
admissibility at boundary values and its failure for each violated bound; the vector field, the
feasible region, the disease-free equilibrium, the reproduction numbers and the next-generation
and Jacobian matrices at exact rational points; explicit solutions of the reduced and full models
and paths that are not solutions; and the main theorems instantiated at `p₁` and `p₂`.
-/

@[expose] public section

open scoped Matrix
open Filter Set

namespace DomainsTest.Biology.Epidemiology.VerticalTransmissionLeakyVaccination

open Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination

/-- **Test parameters with `R₀ > 1`.** `μ = 1/2`, `β = 7`, `ρ = 1/3`, `ε = 2`, `ε₁ = 1/5`,
`ω = 3/4`, `κ = 1/4`, `α = 3`, `γ = 2/5`, `δ₁ = 3/2`, `δ₂ = 7/2`: eleven distinct values. -/
noncomputable def p₁ : Params := ⟨1 / 2, 7, 1 / 3, 2, 1 / 5, 3 / 4, 1 / 4, 3, 2 / 5, 3 / 2, 7 / 2⟩

/-- **Test parameters with `R₀ < 1`.** The parameters of `p₁` with `β = 1`. -/
noncomputable def p₂ : Params := ⟨1 / 2, 1, 1 / 3, 2, 1 / 5, 3 / 4, 1 / 4, 3, 2 / 5, 3 / 2, 7 / 2⟩

/-- **A test state.** `(E, I, L, S, V) = (1/10, 1/20, 1/30, 1/2, 1/5)`. -/
noncomputable def x₁ : State := Sum.elim (Sum.elim ![1 / 10] ![1 / 20, 1 / 30]) ![1 / 2, 1 / 5]

/-! ### Admissible parameters -/

/-- `p₁` is admissible. -/
theorem hp₁ : p₁.IsAdmissible := by constructor <;> norm_num [p₁]

/-- `p₂` is admissible. -/
theorem hp₂ : p₂.IsAdmissible := by constructor <;> norm_num [p₂]

/-- Boundary values `β = ε = ε₁ = ω = δ₁ = δ₂ = 0` and `ρ = κ = γ = 1` are admissible. -/
example : (⟨1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0⟩ : Params).IsAdmissible := by
  constructor <;> norm_num

/-- Boundary values `ρ = κ = γ = 0` are admissible. -/
example : (⟨1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1⟩ : Params).IsAdmissible := by
  constructor <;> norm_num

/-- `μ = 0` violates `μ_pos`. -/
example :
    ¬ (⟨0, 7, 1 / 3, 2, 1 / 5, 3 / 4, 1 / 4, 3, 2 / 5, 3 / 2, 7 / 2⟩ : Params).IsAdmissible :=
  fun h => by have := h.μ_pos; norm_num at this

/-- `β = -1` violates `β_nonneg`. -/
example :
    ¬ (⟨1 / 2, -1, 1 / 3, 2, 1 / 5, 3 / 4, 1 / 4, 3, 2 / 5, 3 / 2, 7 / 2⟩ : Params).IsAdmissible :=
  fun h => by have := h.β_nonneg; norm_num at this

/-- `ρ = -1` violates `ρ_nonneg`. -/
example :
    ¬ (⟨1 / 2, 7, -1, 2, 1 / 5, 3 / 4, 1 / 4, 3, 2 / 5, 3 / 2, 7 / 2⟩ : Params).IsAdmissible :=
  fun h => by have := h.ρ_nonneg; norm_num at this

/-- `ρ = 2` violates `ρ_le_one`. -/
example :
    ¬ (⟨1 / 2, 7, 2, 2, 1 / 5, 3 / 4, 1 / 4, 3, 2 / 5, 3 / 2, 7 / 2⟩ : Params).IsAdmissible :=
  fun h => by have := h.ρ_le_one; norm_num at this

/-- `ε = -1` violates `ε_nonneg`. -/
example :
    ¬ (⟨1 / 2, 7, 1 / 3, -1, 1 / 5, 3 / 4, 1 / 4, 3, 2 / 5, 3 / 2, 7 / 2⟩ : Params).IsAdmissible :=
  fun h => by have := h.ε_nonneg; norm_num at this

/-- `ε₁ = -1` violates `ε₁_nonneg`. -/
example :
    ¬ (⟨1 / 2, 7, 1 / 3, 2, -1, 3 / 4, 1 / 4, 3, 2 / 5, 3 / 2, 7 / 2⟩ : Params).IsAdmissible :=
  fun h => by have := h.ε₁_nonneg; norm_num at this

/-- `ω = -1` violates `ω_nonneg`. -/
example :
    ¬ (⟨1 / 2, 7, 1 / 3, 2, 1 / 5, -1, 1 / 4, 3, 2 / 5, 3 / 2, 7 / 2⟩ : Params).IsAdmissible :=
  fun h => by have := h.ω_nonneg; norm_num at this

/-- `κ = -1` violates `κ_nonneg`. -/
example :
    ¬ (⟨1 / 2, 7, 1 / 3, 2, 1 / 5, 3 / 4, -1, 3, 2 / 5, 3 / 2, 7 / 2⟩ : Params).IsAdmissible :=
  fun h => by have := h.κ_nonneg; norm_num at this

/-- `κ = 2` violates `κ_le_one`. -/
example :
    ¬ (⟨1 / 2, 7, 1 / 3, 2, 1 / 5, 3 / 4, 2, 3, 2 / 5, 3 / 2, 7 / 2⟩ : Params).IsAdmissible :=
  fun h => by have := h.κ_le_one; norm_num at this

/-- `α = 0` violates `α_pos`. -/
example :
    ¬ (⟨1 / 2, 7, 1 / 3, 2, 1 / 5, 3 / 4, 1 / 4, 0, 2 / 5, 3 / 2, 7 / 2⟩ : Params).IsAdmissible :=
  fun h => by have := h.α_pos; norm_num at this

/-- `γ = -1` violates `γ_nonneg`. -/
example :
    ¬ (⟨1 / 2, 7, 1 / 3, 2, 1 / 5, 3 / 4, 1 / 4, 3, -1, 3 / 2, 7 / 2⟩ : Params).IsAdmissible :=
  fun h => by have := h.γ_nonneg; norm_num at this

/-- `γ = 2` violates `γ_le_one`. -/
example :
    ¬ (⟨1 / 2, 7, 1 / 3, 2, 1 / 5, 3 / 4, 1 / 4, 3, 2, 3 / 2, 7 / 2⟩ : Params).IsAdmissible :=
  fun h => by have := h.γ_le_one; norm_num at this

/-- `δ₁ = -1` violates `δ₁_nonneg`. -/
example :
    ¬ (⟨1 / 2, 7, 1 / 3, 2, 1 / 5, 3 / 4, 1 / 4, 3, 2 / 5, -1, 7 / 2⟩ : Params).IsAdmissible :=
  fun h => by have := h.δ₁_nonneg; norm_num at this

/-- `δ₂ = -1` violates `δ₂_nonneg`. -/
example :
    ¬ (⟨1 / 2, 7, 1 / 3, 2, 1 / 5, 3 / 4, 1 / 4, 3, 2 / 5, 3 / 2, -1⟩ : Params).IsAdmissible :=
  fun h => by have := h.δ₂_nonneg; norm_num at this

/-! ### The vector field and the feasible region -/

/-- The five rates at `x₁` for `p₁`. -/
example : field p₁ x₁ = Sum.elim (Sum.elim ![-13 / 400] ![1 / 50, 7 / 150])
    ![-109 / 120, 889 / 1200] := by
  funext i
  revert i
  norm_num [Sum.forall, Fin.forall_fin_two, field, p₁, x₁]

/-- The five rates for `p₁` at `(E, I, L, S, V) = (1/10, 1/20, 1/30, 3/5, 1/6)`, a state whose
coordinates differ from every parameter value of `p₁`. -/
example : field p₁ (Sum.elim (Sum.elim ![1 / 10] ![1 / 20, 1 / 30]) ![3 / 5, 1 / 6]) =
    Sum.elim (Sum.elim ![151 / 7200] ![1 / 50, 7 / 150]) ![-149 / 120, 7109 / 7200] := by
  funext i
  revert i
  norm_num [Sum.forall, Fin.forall_fin_two, field, p₁]

/-- `x₁` is feasible. -/
example : x₁ ∈ feasible := by
  norm_num [feasible, MathlibExt.Analysis.ODE.solidSimplex, x₁, Sum.forall, Fin.forall_fin_two,
    Fintype.sum_sum_type, Fin.sum_univ_two]

/-- A state with three zero compartments and total exactly `1` is feasible. -/
example : (Sum.elim (Sum.elim ![0] ![0, 0]) ![1 / 2, 1 / 2] : State) ∈ feasible := by
  norm_num [feasible, MathlibExt.Analysis.ODE.solidSimplex, Sum.forall, Fin.forall_fin_two,
    Fintype.sum_sum_type, Fin.sum_univ_two]

/-- A state with total `5/4` is not feasible. -/
example : (Sum.elim (Sum.elim ![1 / 4] ![1 / 4, 1 / 4]) ![1 / 4, 1 / 4] : State) ∉ feasible := by
  norm_num [feasible, MathlibExt.Analysis.ODE.solidSimplex, Sum.forall, Fin.forall_fin_two,
    Fintype.sum_sum_type, Fin.sum_univ_two]

/-- A state with a negative exposed fraction is not feasible. -/
example : (Sum.elim (Sum.elim ![-1 / 10] ![0, 0]) ![1 / 2, 0] : State) ∉ feasible := by
  norm_num [feasible, MathlibExt.Analysis.ODE.solidSimplex, Sum.forall, Fin.forall_fin_two,
    Fintype.sum_sum_type, Fin.sum_univ_two]

/-! ### The disease-free equilibrium and the reproduction numbers -/

/-- `S₀ = 5/13` for `p₁`. -/
example : S0 p₁ = 5 / 13 := by norm_num [S0, p₁]

/-- `V₀ = 8/13` for `p₁`. -/
example : V0 p₁ = 8 / 13 := by norm_num [V0, p₁]

/-- The disease-free equilibrium of `p₁`. -/
example : dfe p₁ = Sum.elim (Sum.elim ![0] ![0, 0]) ![5 / 13, 8 / 13] := by
  funext i
  revert i
  norm_num [Sum.forall, Fin.forall_fin_two, dfe, S0, V0, p₁]

/-- The effective susceptible pool of `p₁` is `7/13`. -/
example : susceptiblePool p₁ = 7 / 13 := by norm_num [susceptiblePool, S0, V0, p₁]

/-- `R_E = 5/111` for `p₁`. -/
example : RE p₁ = 5 / 111 := by norm_num [RE, p₁]

/-- `R_I = 294/481` for `p₁`. -/
example : RI p₁ = 294 / 481 := by norm_num [RI, p₁]

/-- `R_L = 441/962` for `p₁`. -/
example : RL p₁ = 441 / 962 := by norm_num [RL, p₁]

/-- `R₀ = 3217/2886 > 1` for `p₁`. -/
theorem R0_p₁ : R0 p₁ = 3217 / 2886 := by norm_num [R0, RE, RI, RL, p₁]

/-- `R₀ = 571/2886 < 1` for `p₂`. -/
theorem R0_p₂ : R0 p₂ = 571 / 2886 := by norm_num [R0, RE, RI, RL, p₂]

/-! ### The next-generation matrices and the Jacobian -/

/-- New infections at `S = 1/2`, `V = 1/5`, `(E, I, L) = (1/10, 1/20, 1/30)` for `p₁`. -/
example : newInfections p₁ (1 / 2) (1 / 5) (Sum.elim ![1 / 10] ![1 / 20, 1 / 30]) =
    Sum.elim ![27 / 80] ![0, 0] := by
  funext i
  revert i
  norm_num [Sum.forall, Fin.forall_fin_two, newInfections, p₁]

/-- Transfers at `(E, I, L) = (1/10, 1/20, 1/30)` for `p₁`. -/
example : transfers p₁ (Sum.elim ![1 / 10] ![1 / 20, 1 / 30]) =
    Sum.elim ![37 / 100] ![-1 / 50, -7 / 150] := by
  funext i
  revert i
  norm_num [Sum.forall, Fin.forall_fin_two, transfers, p₁]

/-- `F (1, 10, 100) = (32353/78, 0, 0)` for `p₁`. -/
example : ngmF p₁ *ᵥ Sum.elim ![1] ![10, 100] = Sum.elim ![32353 / 78] ![0, 0] := by
  funext i
  revert i
  norm_num [Sum.forall, Fin.forall_fin_two, ngmF, susceptiblePool, S0, V0, p₁, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, Matrix.sub_apply, Matrix.zero_apply, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr]

/-- `V (1, 10, 100) = (37/10, 94/5, 1991/5)` for `p₁`. -/
example : ngmV p₁ *ᵥ Sum.elim ![1] ![10, 100] = Sum.elim ![37 / 10] ![94 / 5, 1991 / 5] := by
  funext i
  revert i
  norm_num [Sum.forall, Fin.forall_fin_two, ngmV, p₁, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, Matrix.sub_apply,
      Matrix.zero_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

/-- `V⁻¹ (1, 10, 100) = (10/37, 191/37, 1859/74)` for `p₁`. -/
example : ngmVInv p₁ *ᵥ Sum.elim ![1] ![10, 100] = Sum.elim ![10 / 37] ![191 / 37, 1859 / 74] := by
  funext i
  revert i
  norm_num [Sum.forall, Fin.forall_fin_two, ngmVInv, p₁, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, Matrix.sub_apply,
      Matrix.zero_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

/-- `C (1, 10, 100) = (-23113/78, -7687/65)` for `p₁`. -/
example : dfeCoupling p₁ *ᵥ Sum.elim ![1] ![10, 100] = ![-23113 / 78, -7687 / 65] := by
  funext i
  revert i
  norm_num [Fin.forall_fin_two, dfeCoupling, S0, V0, p₁, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, Matrix.sub_apply,
      Matrix.zero_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

/-- `D (1, 10) = (5, -21/2)` for `p₁`. -/
example : dfeUninfected p₁ *ᵥ ![1, 10] = ![5, -21 / 2] := by
  funext i
  revert i
  norm_num [Fin.forall_fin_two, dfeUninfected, p₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, Matrix.sub_apply, Matrix.zero_apply, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr]

/-- The Jacobian at `P₀` applied to `(1, 10, 100, 1000, 10000)` for `p₁`. -/
example : dfeJacobian p₁ *ᵥ Sum.elim (Sum.elim ![1] ![10, 100]) ![1000, 10000] = Sum.elim
    (Sum.elim ![80161 / 195] ![-94 / 5, -1991 / 5]) ![366887 / 78, -690187 / 65] := by
  funext i
  revert i
  norm_num [Sum.forall, Fin.forall_fin_two, dfeJacobian, ngmF, ngmV, dfeCoupling, dfeUninfected,
    susceptiblePool, S0, V0, p₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
    Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne, Matrix.sub_apply, Matrix.zero_apply, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr]

/-! ### Solutions -/

/-- **Test parameters without transmission.** The parameters of `p₁` with `β = 0`. -/
noncomputable def p₀ : Params := ⟨1 / 2, 0, 1 / 3, 2, 1 / 5, 3 / 4, 1 / 4, 3, 2 / 5, 3 / 2, 7 / 2⟩

/-- **An explicit solution without transmission.** For `p₀`,
`(E, I, L) = (0, e^{-2t}, 2 e^{-4t})` and `(S, V) = (5/13 + (3/4) e^{-t/2}, 8/13 + 2 e^{-t/2})`. -/
noncomputable def sol₀ (t : ℝ) : State :=
  Sum.elim (Sum.elim ![0] ![Real.exp (-2 * t), 2 * Real.exp (-4 * t)])
    ![5 / 13 + 3 / 4 * Real.exp (-(1 / 2) * t), 8 / 13 + 2 * Real.exp (-(1 / 2) * t)]

private theorem hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun t => Real.exp (c * t)) (Real.exp (c * t) * c) t := by
  simpa using ((hasDerivAt_id t).const_mul c).exp

/-- `sol₀` solves the reduced model for `p₀`. -/
theorem isSolution_sol₀ : IsSolution p₀ sol₀ := by
  intro t _
  rw [hasDerivAt_pi]
  simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
    simp only [field, p₀, one_div, sol₀, neg_mul, Fin.isValue, Sum.elim_inr, Matrix.cons_val_zero,
        zero_mul, Sum.elim_inl, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero,
        sub_self, zero_sub, sub_zero]
  · refine (hasDerivAt_exp_mul (-2) t).congr_deriv ?_
    simp only [neg_mul, mul_neg, field, p₀, one_div, sol₀, Fin.isValue, Sum.elim_inr,
        Matrix.cons_val_zero, zero_mul, Sum.elim_inl, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, add_zero, sub_self, zero_sub, sub_zero, neg_inj]
    ring
  · refine ((hasDerivAt_exp_mul (-4) t).const_mul 2).congr_deriv ?_
    simp only [neg_mul, mul_neg, field, p₀, one_div, sol₀, Fin.isValue, Sum.elim_inr,
        Matrix.cons_val_zero, zero_mul, Sum.elim_inl, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, add_zero, sub_self, zero_sub, sub_zero, neg_inj]
    ring
  · refine (((hasDerivAt_exp_mul (-(1 / 2)) t).const_mul (3 / 4)).const_add (5 / 13)).congr_deriv ?_
    simp only [one_div, neg_mul, mul_neg, field, p₀, sol₀, Fin.isValue, Sum.elim_inr,
        Matrix.cons_val_zero, zero_mul, Sum.elim_inl, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, add_zero, sub_self, zero_sub, sub_zero]
    ring
  · refine (((hasDerivAt_exp_mul (-(1 / 2)) t).const_mul 2).const_add (8 / 13)).congr_deriv ?_
    simp only [one_div, neg_mul, mul_neg, field, p₀, sol₀, Fin.isValue, Sum.elim_inr,
        Matrix.cons_val_zero, zero_mul, Sum.elim_inl, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, add_zero, sub_self, zero_sub, sub_zero]
    ring

/-- **An explicit recovered fraction.** `R = -e^{-2t} - 2 e^{-4t} + 3 e^{-t/2}`. -/
noncomputable def rsol₀ (t : ℝ) : ℝ :=
  -Real.exp (-2 * t) - 2 * Real.exp (-4 * t) + 3 * Real.exp (-(1 / 2) * t)

private theorem hasDerivAt_rsol₀ (t : ℝ) : HasDerivAt rsol₀
    (2 * Real.exp (-2 * t) + 8 * Real.exp (-4 * t) - 3 / 2 * Real.exp (-(1 / 2) * t)) t := by
  refine (((hasDerivAt_exp_mul (-2) t).neg.sub ((hasDerivAt_exp_mul (-4) t).const_mul 2)).add
    ((hasDerivAt_exp_mul (-(1 / 2)) t).const_mul 3)).congr_deriv ?_
  ring

/-- `sol₀` with `R = rsol₀` solves the full model for `p₀`. -/
example : IsFullSolution p₀ sol₀ rsol₀ := by
  refine ⟨isSolution_sol₀, fun t _ => (hasDerivAt_rsol₀ t).congr_deriv ?_⟩
  simp only [neg_mul, one_div, p₀, sol₀, Fin.isValue, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, rsol₀]
  ring

/-- With `R = e^{-t}` the pair does not solve the full model: at `t = 0`, `R' = -1` while
`δ₁ I + δ₂ L - μ R = 8`. -/
example : ¬ IsFullSolution p₀ sol₀ (fun t => Real.exp (-1 * t)) := by
  rintro ⟨-, h⟩
  have h1 := (h 0 le_rfl).unique (hasDerivAt_exp_mul (-1) 0)
  norm_num [p₀, sol₀] at h1

/-- A function that solves the model only for times after `-1` is a forward solution. -/
example : IsSolution p₁ (fun t => if t < -1 then x₁ else dfe p₁) := by
  intro t ht
  have e : (if t < -1 then x₁ else dfe p₁) = dfe p₁ := by simp [show ¬ t < -1 by linarith]
  have hev : (fun s => if s < -1 then x₁ else dfe p₁) =ᶠ[nhds t] fun _ => dfe p₁ := by
    filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < t)] with s hs
    simp [show ¬ s < -1 from not_lt.2 (le_of_lt hs)]
  change HasDerivAt _ (field p₁ (if t < -1 then x₁ else dfe p₁)) t
  rw [e, field_dfe hp₁]
  exact (hasDerivAt_const t (dfe p₁)).congr_of_eventuallyEq hev

/-- A function with a jump at time `0` is not a forward solution. -/
example : ¬ IsSolution p₁ (fun t => if t < 0 then x₁ else dfe p₁) := by
  intro h
  have hc := (h 0 le_rfl).continuousAt
  have h1 : Tendsto (fun t : ℝ => if t < 0 then x₁ else dfe p₁) (nhdsWithin (0 : ℝ) (Iio 0))
      (nhds x₁) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [show s < 0 from hs]
  have h2 := tendsto_nhds_unique h1 (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have h3 := congrFun h2 (Sum.inl (Sum.inl 0))
  norm_num [x₁, dfe] at h3

/-- The affine path `x₁ + t f(x₁)` with the rates `f(x₁)` at the start is not a solution. -/
example : ¬ IsSolution p₁ (fun t => x₁ + t • field p₁ x₁) := by
  intro h
  have h2 : HasDerivAt (fun t : ℝ => x₁ + t • field p₁ x₁) (field p₁ x₁) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (field p₁ x₁)).const_add x₁
  have h3 := congrFun ((h 1 zero_le_one).unique h2) (Sum.inl (Sum.inr 0))
  norm_num [field, p₁, x₁] at h3

/-- A constant path at the non-equilibrium `x₁` with `R = 23/60` (so that `R' = 0` matches the
`R`-equation) does not solve the full model. -/
example : ¬ IsFullSolution p₀ (fun _ => x₁) (fun _ => 23 / 60) := by
  rintro ⟨h, -⟩
  have h3 := congrFun ((h 0 le_rfl).unique (hasDerivAt_const 0 x₁)) (Sum.inl (Sum.inr 0))
  norm_num [field, p₀, x₁] at h3

/-- `R` may be arbitrary before time `-1`: the full model is required only from time `0` on. -/
example : IsFullSolution p₀ sol₀ (fun t => rsol₀ t + if t < -1 then 1 else 0) := by
  refine ⟨isSolution_sol₀, fun t ht => ?_⟩
  have hev : (fun s => rsol₀ s + if s < -1 then (1 : ℝ) else 0) =ᶠ[nhds t] rsol₀ := by
    filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < t)] with s hs
    simp [show ¬ s < -1 from not_lt.2 (le_of_lt hs)]
  have e : (if t < -1 then (1 : ℝ) else 0) = 0 := by simp [show ¬ t < -1 by linarith]
  refine ((hasDerivAt_rsol₀ t).congr_of_eventuallyEq hev).congr_deriv ?_
  beta_reduce
  rw [e]
  simp only [neg_mul, one_div, p₀, sol₀, Fin.isValue, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, rsol₀, add_zero]
  ring

/-- `R` with a jump at time `0` does not solve the full model. -/
example : ¬ IsFullSolution p₀ sol₀ (fun t => rsol₀ t + if t < 0 then 1 else 0) := by
  rintro ⟨-, h⟩
  have hj : ContinuousAt (fun t : ℝ => if t < 0 then (1 : ℝ) else 0) 0 := by
    have h' := (h 0 le_rfl).continuousAt.sub (hasDerivAt_rsol₀ 0).continuousAt
    have e : ((fun t : ℝ => rsol₀ t + if t < 0 then (1 : ℝ) else 0) - rsol₀) =
        fun t : ℝ => if t < 0 then (1 : ℝ) else 0 := by
      funext t
      simp
    rwa [e] at h'
  have h1 : Tendsto (fun t : ℝ => if t < 0 then (1 : ℝ) else 0) (nhdsWithin (0 : ℝ) (Iio 0))
      (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [show s < 0 from hs]
  have h2 := tendsto_nhds_unique h1 (hj.tendsto.mono_left nhdsWithin_le_nhds)
  norm_num at h2

/-! ### The theorems at the test parameters -/

/-- For `p₁` (`R₀ > 1`) there is exactly one feasible equilibrium with `E > 0`. -/
example : ∃! x : State, x ∈ feasible ∧ field p₁ x = 0 ∧ 0 < x (Sum.inl (Sum.inl 0)) :=
  existsUnique_endemic hp₁ (by rw [R0_p₁]; norm_num)

/-- For `p₁` the disease-free equilibrium is unstable. -/
example : ∃ η > 0, ∀ δ > 0, ∃ x : ℝ → State, IsSolution p₁ x ∧ x 0 ∈ feasible ∧
    ‖x 0 - dfe p₁‖ < δ ∧ ∃ t, 0 ≤ t ∧ η ≤ ‖x t - dfe p₁‖ :=
  dfe_unstable hp₁ (by rw [R0_p₁]; norm_num)

/-- For `p₂` (`R₀ < 1`) solutions near the disease-free equilibrium decay exponentially. -/
example : ∃ δ K a : ℝ, 0 < δ ∧ 0 < K ∧ 0 < a ∧ ∀ x : ℝ → State, IsSolution p₂ x →
    ‖x 0 - dfe p₂‖ < δ → ∀ t, 0 ≤ t → ‖x t - dfe p₂‖ ≤ K * Real.exp (-(a * t)) * ‖x 0 - dfe p₂‖ :=
  dfe_decay_of_R0_lt_one hp₂ (by rw [R0_p₂]; norm_num)

/-- For `p₂` the disease-free equilibrium is the only feasible equilibrium. -/
example {x : State} (hx : x ∈ feasible) (hf : field p₂ x = 0) : x = dfe p₂ :=
  eq_dfe_of_R0_le_one hp₂ (by rw [R0_p₂]; norm_num) hx hf

/-- For `p₁`, vaccinating susceptibles at rate `2` gives a smaller `R₀` than not vaccinating. -/
example : R0 { p₁ with ε := 2 } < R0 { p₁ with ε := 0 } :=
  R0_strictAntiOn hp₁ (by norm_num [p₁]) (by norm_num [p₁]) (by norm_num) (by norm_num)
    (by norm_num)

end DomainsTest.Biology.Epidemiology.VerticalTransmissionLeakyVaccination
