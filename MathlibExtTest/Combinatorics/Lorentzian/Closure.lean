/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Lorentzian.Closure
import MathlibExt.Combinatorics.BivariateLorentzian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open Finsupp MvPolynomial
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials
open MathlibExt.Combinatorics.LorentzianToolboxWanted
open MathlibExt.Combinatorics.Lorentzian

-- With at least one variable, the Lorentzian polynomials form a closed set.
example (n d : ℕ) (hn : 0 < n) : IsClosed (L n d) :=
  theorem_2_25 n d hn ▸ isClosed_closure

-- Strictly Lorentzian polynomials are Lorentzian.
example (n d : ℕ) (hn : 0 < n) : Ŀ n d ⊆ L n d :=
  theorem_2_25 n d hn ▸ subset_closure

-- The inclusion of the closure in `L n d` needs no variables, unlike the equality.
example (d : ℕ) : closure (Ŀ 0 d) ⊆ L 0 d :=
  MathlibExt.Combinatorics.Lorentzian.closure_strict_subset_L d

-- `x³ + y³` (Brändén and Huh, Example 2.4) has Lorentzian partial derivatives but is not a limit
-- of strictly Lorentzian polynomials: its positive endpoint coefficients enclose a zero.
private noncomputable def cubic : H 2 3 :=
  ⟨X 0 ^ 3 + X 1 ^ 3, (isHomogeneous_X_pow 0 3).add (isHomogeneous_X_pow 1 3)⟩

example : cubic ∉ closure (Ŀ 2 3) := by
  rw [theorem_2_25 2 3 (by decide)]
  intro h
  have hg := ((bivariate_mem_L_iff cubic).1 h).2.2 0 1 3 (by decide) (by decide) (by decide)
  norm_num [cubic, coeff_X_pow, Finsupp.ext_iff, Fin.forall_fin_two] at hg

-- `diag(1, -1)` has the Lorentzian signature at `e₀`, so it has at most one positive eigenvalue.
private theorem strictLorAt_diag : StrictLorAt !![(1 : ℝ), 0; 0, -1] (Pi.single 0 1) := by
  refine ⟨by simp [bform], fun v hv h0 => ?_⟩
  have h0' : v 0 = 0 := by simp [bform] at h0; exact h0
  have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> simp [h0', h1])
  have : bform !![(1 : ℝ), 0; 0, -1] v v = -(v 1 ^ 2) := by
    simp [bform, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h0']; ring
  rw [this]
  exact neg_lt_zero.2 (by positivity)

example : AtMostOnePos !![(1 : ℝ), 0; 0, -1] :=
  strictLorAt_diag.atMostOnePos
    (Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl)

-- Partial derivatives of a `c`-Rayleigh polynomial are `c`-Rayleigh (Lemma 2.20 (1)), and
-- homogeneous `c`-Rayleigh polynomials have M-convex support (Theorem 2.23).
example {c : ℝ} {f : MvPolynomial (Fin 3) ℝ} (hf : IsRayleigh c f) (hhom : f.IsHomogeneous 4) :
    MathlibExt.Combinatorics.Matroid.MConvex.IsMConvex
      ((pderiv 0 (pderiv 2 f)).support : Set (Fin 3 →₀ ℕ)) :=
  isMConvex_support_of_isRayleigh ((hhom.pderiv (i := 2)).pderiv (i := 0))
    ((hf.pderiv 2).pderiv 0)

-- `w₀ w₁` is Lorentzian, and so is its image `w₀ w₁ + θ w₁²` under `1 + θ w₁ ∂₀`
-- (Proposition 2.7).
private noncomputable def mixedQuad : H 2 2 :=
  ⟨X 0 * X 1, (isHomogeneous_X ℝ 0).mul (isHomogeneous_X ℝ 1)⟩

private theorem mixedQuad_mem_L : mixedQuad ∈ L 2 2 := by
  refine (mem_L_two_iff mixedQuad).2 ⟨fun m => ?_,
    atMostOnePos_of_nonpos_on_ker (hessian_isSymm mixedQuad) (Pi.single 0 1) fun v hv => ?_⟩
  · show 0 ≤ (X 0 * X 1 : MvPolynomial (Fin 2) ℝ).coeff m
    rw [X, X, monomial_mul_monomial, coeff_monomial]
    split_ifs <;> norm_num
  · rw [bform_hessian_self]
    have : v 0 = 0 := by simpa using hv
    simp [mixedQuad, this]

example {θ : ℝ} (hθ : 0 ≤ θ) : shiftOpH θ 1 0 mixedQuad ∈ L 2 2 :=
  shiftOpH_mem_L mixedQuad_mem_L hθ 1 0

-- `w₀² + 4 w₀ w₁ + w₁²` is strictly Lorentzian: its coefficients are positive and its Hessian
-- `!![2, 4; 4, 2]` has the Lorentzian signature at `(1, 1)` (Lemma 2.5).
private noncomputable def strictQuad : H 2 2 :=
  ⟨X 0 ^ 2 + C 4 * (X 0 * X 1) + X 1 ^ 2,
    ((isHomogeneous_X_pow 0 2).add (((isHomogeneous_X ℝ 0).mul (isHomogeneous_X ℝ 1)).C_mul 4)).add
      (isHomogeneous_X_pow 1 2)⟩

private theorem hessian_strictQuad : strictQuad.hessian = !![2, 4; 4, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [H.hessian, strictQuad, coeff_X_pow, coeff_X_mul', coeff_X, Finsupp.ext_iff,
      Fin.forall_fin_two, Finsupp.single_apply]

private theorem strictQuad_mem_P : strictQuad ∈ P 2 2 := by
  intro m hm
  have hm' : m = single 0 (m 0) + single 1 (m 1) := by
    ext i; fin_cases i <;> simp
  have hs : m 0 + m 1 = 2 := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hm
  obtain ⟨a, ha⟩ : ∃ a, m 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, m 1 = b := ⟨_, rfl⟩
  rw [ha, hb] at hm' hs
  subst hm'
  obtain rfl : b = 2 - a := by omega
  have : a ≤ 2 := by omega
  interval_cases a <;>
    norm_num [strictQuad, coeff_X_pow, coeff_X_mul', coeff_X, Finsupp.ext_iff,
      Fin.forall_fin_two, Finsupp.single_apply]

example : strictQuad ∈ Ŀ 2 2 := by
  refine (mem_strict_two_iff strictQuad).2 ⟨strictQuad_mem_P, fun _ => 1, ?_⟩
  rw [hessian_strictQuad]
  refine ⟨by norm_num [bform, dotProduct, Matrix.mulVec, Fin.sum_univ_two], fun v hv h0 => ?_⟩
  have h0' : v 1 = - v 0 := by
    simp [bform, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h0; linarith
  have h1 : v 0 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> simp [h0', h1])
  have : bform !![(2 : ℝ), 4; 4, 2] v v = -4 * v 0 ^ 2 := by
    simp [bform, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h0']; ring
  rw [this]
  have := pow_pos (abs_pos.2 h1) 2
  rw [sq_abs] at this
  linarith
