/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NortonSimonContainment
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for tumor containment in sensitive–resistant models
-/

@[expose] public section

open Set Domains.Biology.CancerGenomics.NortonSimonContainment

namespace DomainsTest.Biology.CancerGenomics.NortonSimonContainment

/-- A toy model: `f_N(N, R, L) = 1 - L`, `f_R(N, R) = 1`, `R₀ = 1`, `L_max = 2`. -/
def toy : Model where
  fN := fun _ _ L => 1 - L
  fR := fun _ _ => 1
  R₀ := 1
  Lmax := 2

/-- The toy model satisfies the hypotheses. -/
theorem toy_hypotheses : toy.Hypotheses where
  Lmax_nonneg := by norm_num [toy]
  fN_antitone := by
    intro N R L L' _ _ _ hLL' _
    dsimp only [toy]
    linarith
  fN_pos_zero := by
    intro N R _ _
    norm_num [toy]
  fR_pos := by
    intro N R _ _
    norm_num [toy]
  fR_antitone := by
    intro N N' R _ _ _
    norm_num [toy]
  fN_contDiff := ⟨univ, isOpen_univ, subset_univ _, by
    dsimp only [toy]
    exact (contDiff_const.sub (contDiff_snd.comp contDiff_snd)).contDiffOn⟩
  fR_contDiff := ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩

/-- A model whose total growth rate increases with the dose. -/
def badDose : Model where
  fN := fun _ _ L => L
  fR := fun _ _ => 1
  R₀ := 1
  Lmax := 2

/-- A total growth rate increasing in the dose violates the hypotheses. -/
theorem not_badDose_hypotheses : ¬ badDose.Hypotheses := fun h => by
  have := h.fN_antitone 1 1 0 1 (by norm_num [badDose]) le_rfl le_rfl zero_le_one
    (by norm_num [badDose])
  norm_num [badDose] at this

/-- A model whose resistant growth rate increases with the total size. -/
def badCompetition : Model where
  fN := fun _ _ L => 1 - L
  fR := fun N _ => N
  R₀ := 1
  Lmax := 2

/-- A resistant growth rate increasing in the total size violates the hypotheses. -/
theorem not_badCompetition_hypotheses : ¬ badCompetition.Hypotheses := fun h => by
  have := h.fR_antitone 1 2 1 (by norm_num [badCompetition]) le_rfl (by norm_num)
  norm_num [badCompetition] at this

/-- Untreated growth `N(t) = 2 + t`, `R(t) = 1 + t` solves the toy model from `N₀ = 2`. -/
theorem toy_isSolution :
    toy.IsSolution 2 (fun _ => 0) (fun t => 2 + t) (fun t => 1 + t) where
  N_zero := by norm_num
  R_zero := by norm_num [toy]
  dose_mem := fun _ _ => by norm_num [toy]
  continuousOn_N := by fun_prop
  continuousOn_R := by fun_prop
  hasDerivWithinAt_N := fun t _ => by
    convert ((hasDerivAt_id' t).const_add 2).hasDerivWithinAt (s := Ici t) using 1
    norm_num [toy]
  hasDerivWithinAt_R := fun t _ => by
    convert ((hasDerivAt_id' t).const_add 1).hasDerivWithinAt (s := Ici t) using 1
    norm_num [toy]
  R_lt_N := fun t _ => by linarith

/-- A total size growing at rate `2` does not solve the untreated toy model. -/
theorem not_toy_isSolution_rate :
    ¬ toy.IsSolution 2 (fun _ => 0) (fun t => 2 + 2 * t) (fun t => 1 + t) := by
  intro h
  have h1 := h.hasDerivWithinAt_N 0 le_rfl
  have h2 : HasDerivWithinAt (fun t : ℝ => 2 + 2 * t) 2 (Ici 0) 0 := by
    convert (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 2).hasDerivWithinAt using 1
    norm_num
  have := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici (0 : ℝ)) h1 h2
  norm_num [toy] at this

/-- A tumor with no sensitive cells (`N = R`) is not a solution. -/
theorem not_toy_isSolution_no_sensitive :
    ¬ toy.IsSolution 1 (fun _ => 0) (fun t => 1 + t) (fun t => 1 + t) := fun h => by
  have := h.R_lt_N 0 le_rfl
  norm_num at this

/-- Treating at `L_max` always is an alternative treatment. -/
example : toy.IsAlternative 2 (fun _ => toy.Lmax) (fun t => 2 + t) := fun _ _ _ => rfl

/-- Never treating is not an alternative treatment once the tumor exceeds `N_tol`. -/
example : ¬ toy.IsAlternative 2 (fun _ => 0) (fun t => 2 + t) := fun h => by
  have := h 1 zero_le_one (by norm_num)
  norm_num [toy] at this

/-- Holding the toy tumor at `N_tol = 2` with the stabilizing dose `1` is containment. -/
theorem toy_isContainment :
    toy.IsContainment 2 (fun _ => 1) (fun _ => 2) (fun t => 1 + t) := by
  intro t _
  refine ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _),
    fun _ _ => by norm_num [toy], fun _ h => ?_⟩
  exact (h 1 ⟨zero_le_one, by norm_num [toy]⟩ (by norm_num [toy])).elim

/-- Not treating at `N_tol` while a stabilizing dose exists is not containment. -/
theorem not_toy_isContainment_untreated :
    ¬ toy.IsContainment 2 (fun _ => 0) (fun _ => 2) (fun t => 1 + t) := fun h => by
  have := (h 0 le_rfl).2.2.1 rfl ⟨1, ⟨zero_le_one, by norm_num [toy]⟩, by norm_num [toy]⟩
  norm_num [toy] at this

/-- Treating while `N < N_tol` is not containment. -/
theorem not_toy_isContainment_below :
    ¬ toy.IsContainment 2 (fun _ => 1) (fun _ => 1) (fun t => 1 + t) := fun h => by
  have := (h 0 le_rfl).1 (by norm_num)
  norm_num at this

/-- A Norton–Simon-type model: `S' = S (1 - L)` and `R' = R` written as
`f_N(N, R, L) = (N - R)(1 - L) + R`, `f_R(N, R) = R`, with `R₀ = 1` and `L_max = 2`. -/
def ns : Model where
  fN := fun N R L => (N - R) * (1 - L) + R
  fR := fun _ R => R
  R₀ := 1
  Lmax := 2

/-- The Norton–Simon-type model satisfies the hypotheses. -/
theorem ns_hypotheses : ns.Hypotheses where
  Lmax_nonneg := by norm_num [ns]
  fN_antitone := by
    intro N R L L' _ hRN _ hLL' _
    dsimp only [ns]
    nlinarith
  fN_pos_zero := by
    intro N R hR hRN
    dsimp only [ns] at hR ⊢
    linarith
  fR_pos := by
    intro N R hR _
    dsimp only [ns] at hR ⊢
    linarith
  fR_antitone := by
    intro N N' R _ _ _
    dsimp only [ns]
    exact le_rfl
  fN_contDiff := ⟨univ, isOpen_univ, subset_univ _, by
    dsimp only [ns]
    exact (((contDiff_fst.sub (contDiff_fst.comp contDiff_snd)).mul
      (contDiff_const.sub (contDiff_snd.comp contDiff_snd))).add
      (contDiff_fst.comp contDiff_snd)).contDiffOn⟩
  fR_contDiff := ⟨univ, isOpen_univ, subset_univ _, by
    dsimp only [ns]
    exact contDiff_snd.contDiffOn⟩

/-- Under a constant dose `c ∈ [0, 2]`, `N(t) = e^{(1 - c) t} + e^t` and `R(t) = e^t` solve the
Norton–Simon-type model from `N₀ = 2`. -/
theorem ns_isSolution (c : ℝ) (hc : c ∈ Icc 0 2) :
    ns.IsSolution 2 (fun _ => c) (fun t => Real.exp ((1 - c) * t) + Real.exp t) Real.exp where
  N_zero := by norm_num
  R_zero := by simp [ns]
  dose_mem := fun _ _ => hc
  continuousOn_N := by fun_prop
  continuousOn_R := Real.continuous_exp.continuousOn
  hasDerivWithinAt_N := fun t _ => by
    have h1 := ((hasDerivAt_id' t).const_mul (1 - c)).exp
    convert (h1.add (Real.hasDerivAt_exp t)).hasDerivWithinAt (s := Ici t) using 1
    dsimp only [ns]
    ring
  hasDerivWithinAt_R := fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt
  R_lt_N := fun t _ => by linarith [Real.exp_pos ((1 - c) * t)]

/-- Non-vacuity of the comparison at equal resistant populations: without treatment the tumor
is at least as large as under the dose `1` when the resistant populations agree. -/
example (t : ℝ) (ht : 0 ≤ t) :
    Real.exp ((1 - 1) * t) + Real.exp t ≤ Real.exp ((1 - 0) * t) + Real.exp t :=
  (Model.clock_comparison ns_hypotheses (ns_isSolution 0 ⟨le_rfl, by norm_num⟩)
    (ns_isSolution 1 ⟨zero_le_one, by norm_num⟩) le_rfl
    fun _ _ _ _ _ _ => zero_le_one).1 t t ht ht rfl

/-- Non-vacuity of the dose ordering for the constant doses `0 ≤ 2`. -/
example (t : ℝ) (ht : 0 ≤ t) : Real.exp t ≤ Real.exp t :=
  Model.resistant_le_of_const_dose_le ns_hypotheses (by norm_num : (0 : ℝ) ≤ 2)
    (ns_isSolution 0 ⟨le_rfl, by norm_num⟩) (ns_isSolution 2 ⟨by norm_num, le_rfl⟩) t ht

end DomainsTest.Biology.CancerGenomics.NortonSimonContainment
