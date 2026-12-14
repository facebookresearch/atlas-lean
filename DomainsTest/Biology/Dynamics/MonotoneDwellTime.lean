/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.MonotoneDwellTime
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for stationary entry-jump dwell times

A reversible three-state path has missing edges and a two-state mesostate with unequal exit
rates. A directed three-state cycle has infinite entropy production and exponential singleton
dwell times without detailed balance. Its two-state dwell density increases from zero, peaks
above its initial value, and has survival with negative curvature at zero, giving unconditional
instances of all three obstructions.

Sources: R. Shelansky, S. Abrahamsson, C. R. Brown, M. Doody, T. L. Lenstra, D. R. Larson and
H. Boeger, "Single gene analysis in yeast suggests nonequilibrium regulatory dynamics for
transcription", Nature Communications 15 (2024), 6226, Results (Figs. 2–3) and Supplementary
Information (Corollary 1, Theorem 4), https://doi.org/10.1038/s41467-024-50419-5;
Y. Tu, "The nonequilibrium mechanism for ultrasensitivity in a biological switch: sensing by
Maxwell's demons", PNAS 105 (2008), 11737–11741, https://doi.org/10.1073/pnas.0804641105.
-/

namespace DomainsTest.Biology.MonotoneDwellTime

open Finset Matrix ProbabilityTheory Filter WantedExt.Biology.MonotoneDwellTimeWanted
open scoped Topology

private def qEq : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 1, 0; 1, -3, 2; 0, 2, -2]
private def qCycle : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 1, 0; 0, -1, 1; 1, 0, -1]
private noncomputable def π3 : Fin 3 → ℝ := fun _ => 1 / 3
private def mesostate : Finset (Fin 3) := {0, 1}

private theorem rate_eq : IsRateMatrix qEq := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [qEq] at *
  · intro i
    fin_cases i <;> norm_num [qEq, Fin.sum_univ_three]

private theorem rate_cycle : IsRateMatrix qCycle := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [qCycle] at *
  · intro i
    fin_cases i <;> norm_num [qCycle, Fin.sum_univ_three]

private theorem irreducible_eq :
    Matrix.IsIrreducible (fun i j => if i = j then 0 else qEq i j) := by
  let W : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i = j then 0 else qEq i j
  change Matrix.IsIrreducible W
  apply (Matrix.isIrreducible_iff_exists_pow_pos (A := W) ?_).mpr
  · intro i j
    fin_cases i <;> fin_cases j <;> solve
    | (refine ⟨1, by norm_num, ?_⟩; rw [pow_one W]; norm_num [W, qEq])
    | (refine ⟨2, by norm_num, ?_⟩; rw [pow_two W, Matrix.mul_apply];
        norm_num [W, Fin.sum_univ_three, qEq])
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [W, qEq]

private theorem irreducible_cycle :
    Matrix.IsIrreducible (fun i j => if i = j then 0 else qCycle i j) := by
  let W : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i = j then 0 else qCycle i j
  change Matrix.IsIrreducible W
  apply (Matrix.isIrreducible_iff_exists_pow_pos (A := W) ?_).mpr
  · intro i j
    fin_cases i <;> fin_cases j <;> solve
    | (refine ⟨1, by norm_num, ?_⟩; rw [pow_one W]; norm_num [W, qCycle])
    | (refine ⟨2, by norm_num, ?_⟩; rw [pow_two W, Matrix.mul_apply];
        norm_num [W, Fin.sum_univ_three, qCycle])
    | (refine ⟨3, by norm_num, ?_⟩; rw [pow_succ W 2, pow_two W];
        simp only [Matrix.mul_apply]; norm_num [Fin.sum_univ_three, W, qCycle])
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [W, qCycle]

private theorem positive_π3 (i : Fin 3) : 0 < π3 i := by norm_num [π3]
private theorem normalized_π3 : ∑ i, π3 i = 1 := by norm_num [π3, Fin.sum_univ_three]

private theorem balance_eq : IsDetailedBalance π3 qEq := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [qEq, π3]

private theorem stationary_eq : π3 ᵥ* qEq = 0 := balance_eq.vecMul_eq_zero rate_eq.sum_row

private theorem stationary_cycle : π3 ᵥ* qCycle = 0 := by
  ext i
  fin_cases i <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, qCycle, π3]

private theorem not_balance_cycle : ¬IsDetailedBalance π3 qCycle := by
  intro h
  have h01 := h 0 1
  norm_num [qCycle, π3] at h01

private theorem entry_flux_equilibrium : entryFlux qEq π3 mesostate = 2 / 3 := by
  have hc : mesostateᶜ = {2} := by decide
  rw [entryFlux, hc]
  norm_num [qEq, π3, mesostate]

private theorem entry_flux_cycle : entryFlux qCycle π3 mesostate = 1 / 3 := by
  have hc : mesostateᶜ = {2} := by decide
  rw [entryFlux, hc]
  norm_num [qCycle, π3, mesostate]

private theorem equilibrium_entropy : entropyProduction qEq π3 = 0 := by
  norm_num [entropyProduction, qEq, π3, Fin.sum_univ_three]

private theorem irreversible_entropy : entropyProduction qCycle π3 = ⊤ := by
  norm_num [entropyProduction, qCycle, π3, Fin.sum_univ_three]

private theorem equilibrium_decay : Tendsto (dwellSurvival qEq π3 mesostate) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, hdecay, _, _, _, _, _, _⟩ :=
    dwellDensity_completelyMonotone qEq π3 mesostate rate_eq irreducible_eq positive_π3
      normalized_π3 stationary_eq (by decide) (by decide)
  exact hdecay

private theorem equilibrium_density_at_zero : 0 < dwellDensity qEq π3 mesostate 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, heq, _, _⟩ :=
    dwellDensity_completelyMonotone qEq π3 mesostate rate_eq irreducible_eq positive_π3
      normalized_π3 stationary_eq (by decide) (by decide)
  obtain ⟨⟨n, c, μ, hcoeff, hnorm, hrepr⟩, _, _, _, _, _⟩ := heq balance_eq
  have hc : 0 < ∑ k, c k := by
    by_contra hn
    have hz : ∑ k, c k = 0 := le_antisymm (le_of_not_gt hn)
      (Finset.sum_nonneg fun k _ => (hcoeff k).1)
    have hcz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => (hcoeff k).1)).mp hz
    have hzero : ∑ k, c k / μ k = 0 := Finset.sum_eq_zero
      (fun k hk => by rw [hcz k hk, zero_div])
    linarith
  rw [hrepr 0 (le_refl _)]
  simpa using hc

private theorem equilibrium_shape (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ iteratedDeriv 4 (dwellDensity qEq π3 mesostate) t ∧
    dwellDensity qEq π3 mesostate (t + 1) ≤ dwellDensity qEq π3 mesostate t ∧
    dwellDensity qEq π3 mesostate t ≤ dwellDensity qEq π3 mesostate 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, heq, _, _⟩ :=
    dwellDensity_completelyMonotone qEq π3 mesostate rate_eq irreducible_eq positive_π3
      normalized_π3 stationary_eq (by decide) (by decide)
  obtain ⟨_, _, hcm, hanti, hmax, _⟩ := heq balance_eq
  refine ⟨?_, hanti ht (by change 0 ≤ t + 1; linarith) (by linarith), hmax t ht⟩
  have hn := hcm 4 t ht
  norm_num at hn
  exact hn

private theorem equilibrium_midpoint (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dwellSurvival qEq π3 mesostate ((s + t) / 2) ≤
      (dwellSurvival qEq π3 mesostate s + dwellSurvival qEq π3 mesostate t) / 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, heq, _, _⟩ :=
    dwellDensity_completelyMonotone qEq π3 mesostate rate_eq irreducible_eq positive_π3
      normalized_π3 stationary_eq (by decide) (by decide)
  obtain ⟨_, _, _, _, _, hc⟩ := heq balance_eq
  have hm := hc.2 hs ht (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hp : (1 / 2 : ℝ) * s + (1 / 2) * t = (s + t) / 2 := by ring
  have hv : (1 / 2 : ℝ) * dwellSurvival qEq π3 mesostate s +
      (1 / 2) * dwellSurvival qEq π3 mesostate t =
      (dwellSurvival qEq π3 mesostate s + dwellSurvival qEq π3 mesostate t) / 2 := by ring
  simpa only [smul_eq_mul, hp, hv] using hm

private theorem irreversible_singleton (t : ℝ) (ht : 0 ≤ t) :
    dwellSurvival qCycle π3 {0} t = Real.exp (-t) ∧
    dwellDensity qCycle π3 {0} t = Real.exp (-t) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hsingle⟩ :=
    dwellDensity_completelyMonotone qCycle π3 {0} rate_cycle irreducible_cycle positive_π3
      normalized_π3 stationary_cycle (by decide) (by decide)
  simpa [qCycle, Fin.sum_univ_three] using (hsingle 0 rfl).2 t ht

private theorem sum_mesostate (f : mesostate → ℝ) :
    ∑ i, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have hu : (univ : Finset mesostate) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  rw [hu]
  simp

private theorem cycle_transition (t : ℝ) :
    ctmcTransition (qCycle.submatrix (fun i : mesostate => i.val) Subtype.val) t =
      Real.exp (-t) •
        (1 + t • (qCycle.submatrix (fun i : mesostate => i.val) Subtype.val + 1)) := by
  let K := qCycle.submatrix (fun i : mesostate => i.val) (fun j : mesostate => j.val)
  let N := K + 1
  have hsq : N ^ 2 = 0 := by
    ext i j
    rw [pow_two, Matrix.mul_apply, sum_mesostate]
    fin_cases i <;> fin_cases j <;> norm_num [N, K, qCycle, Matrix.one_apply]
  have ht2 : (t • N) ^ 2 = 0 := by rw [smul_pow, hsq, smul_zero]
  have hexp : NormedSpace.exp (t • N) = 1 + t • N := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    rw [tsum_eq_sum (s := range 2)]
    · simp [sum_range_succ]
    · intro n hn
      have hn2 : 2 ≤ n := Nat.le_of_not_gt (by simpa using hn)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn2
      rw [pow_add, ht2, zero_mul, smul_zero]
  rw [ctmcTransition_eq_exp_smul_uniformized _ 1 t]
  simpa [ctmcTransition, N, K] using congrArg (fun M => Real.exp (-t) • M) hexp

private theorem cycle_survival (t : ℝ) :
    dwellSurvival qCycle π3 mesostate t = (1 + t) * Real.exp (-t) := by
  have hc : mesostateᶜ = {2} := by decide
  rw [dwellSurvival]
  simp_rw [cycle_transition]
  rw [sum_mesostate]
  simp_rw [sum_mesostate]
  simp only [entryDistribution, entry_flux_cycle]
  norm_num [hc, qCycle, π3, Matrix.one_apply]
  ring

private theorem cycle_density (t : ℝ) :
    dwellDensity qCycle π3 mesostate t = t * Real.exp (-t) := by
  have hs : dwellSurvival qCycle π3 mesostate = fun s => (1 + s) * Real.exp (-s) :=
    funext cycle_survival
  have hd := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).mul
    ((hasDerivAt_id t).neg.exp)
  change HasDerivAt (fun s : ℝ => (1 + s) * Real.exp (-s)) _ t at hd
  rw [dwellDensity, hs, hd.deriv]
  dsimp only [Pi.add_apply, Pi.neg_apply, id_eq]
  ring

private theorem cycle_curvature_at_zero :
    iteratedDeriv 2 (dwellSurvival qCycle π3 mesostate) 0 = -1 := by
  have hs : deriv (dwellSurvival qCycle π3 mesostate) =
      fun s => -(s * Real.exp (-s)) := by
    ext s
    simpa only [dwellDensity, neg_neg] using congrArg Neg.neg (cycle_density s)
  have hd := ((hasDerivAt_id (0 : ℝ)).mul ((hasDerivAt_id (0 : ℝ)).neg.exp)).neg
  change HasDerivAt (fun s : ℝ => -(s * Real.exp (-s))) _ 0 at hd
  rw [iteratedDeriv_succ, iteratedDeriv_one, hs, hd.deriv]
  norm_num

private theorem curvature_obstruction :
    ¬IsDetailedBalance π3 qCycle ∧ 0 < entropyProduction qCycle π3 := by
  have hc : iteratedDeriv 2 (dwellSurvival qCycle π3 mesostate) 0 < 0 := by
    rw [cycle_curvature_at_zero]
    norm_num
  obtain ⟨_, _, _, _, _, _, _, _, _, hob, _⟩ :=
    dwellDensity_completelyMonotone qCycle π3 mesostate rate_cycle irreducible_cycle positive_π3
      normalized_π3 stationary_cycle (by decide) (by decide)
  exact hob (Or.inr (Or.inr ⟨0, le_refl _, hc⟩))

private theorem antitone_obstruction :
    0 < entropyProduction qCycle π3 := by
  have hn : ¬AntitoneOn (dwellDensity qCycle π3 mesostate) (Set.Ici 0) := by
    intro hanti
    have h := hanti (by norm_num : (0 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (by norm_num : (0 : ℝ) ≤ 1)
    rw [cycle_density, cycle_density] at h
    norm_num at h
    exact (not_le_of_gt (Real.exp_pos (-1))) h
  obtain ⟨_, _, _, _, _, _, _, _, _, hob, _⟩ :=
    dwellDensity_completelyMonotone qCycle π3 mesostate rate_cycle irreducible_cycle positive_π3
      normalized_π3 stationary_cycle (by decide) (by decide)
  exact (hob (Or.inl hn)).2

private theorem peak_obstruction :
    0 < entropyProduction qCycle π3 := by
  have hb : BddAbove (dwellDensity qCycle π3 mesostate '' Set.Ici 0) := by
    refine ⟨1, ?_⟩
    rintro y ⟨t, _, rfl⟩
    rw [cycle_density]
    calc
      t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t])
          (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hp : dwellDensity qCycle π3 mesostate 0 <
      sSup (dwellDensity qCycle π3 mesostate '' Set.Ici 0) := by
    apply lt_csSup_of_lt hb ⟨1, by norm_num, rfl⟩
    rw [cycle_density, cycle_density]
    simpa using Real.exp_pos (-1)
  obtain ⟨_, _, _, _, _, _, _, _, _, hob, _⟩ :=
    dwellDensity_completelyMonotone qCycle π3 mesostate rate_cycle irreducible_cycle positive_π3
      normalized_π3 stationary_cycle (by decide) (by decide)
  exact (hob (Or.inr (Or.inl hp))).2

end DomainsTest.Biology.MonotoneDwellTime
