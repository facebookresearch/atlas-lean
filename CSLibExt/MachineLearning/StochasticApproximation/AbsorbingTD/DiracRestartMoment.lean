/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD

/-! Dirac-restart moment estimates for absorbing TD: restarting from a
point mass at an accessible state preserves absorption and gives
probability, `L²` path-increment and zero-residual mean laws. -/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates

variable (S T : Type*) [Fintype S] [Fintype T]

/-- For a Dirac restart at an accessible state, the restarted episode law
is a probability measure, the frozen path increment is `L²`, and a zero
scalar Bellman residual gives a zero mean increment. -/
theorem dirac_restart_increment_moment [DecidableEq S]
    (C : ChainData S T) (h : IsAbsorbingModel S T C)
    (habs : IsAbsorbing S C.Q C.mu) (j : S) (hj : Accessible S T C j)
    (v : S → ℝ) (i : S) :
    let μ := episodeLaw S T C (diracVec S j)
    MeasureTheory.IsProbabilityMeasure μ ∧
      MeasureTheory.MemLp (pathIncrement S T v · i) 2 μ ∧
      (((∑ s', C.Q i s' * v s') + meanReward S T C i - v i) = 0 →
        ∫ ω, pathIncrement S T v ω i ∂μ = 0) := by
  classical
  set C' : ChainData S T := { C with mu := diracVec S j }
  have hnonneg : ∀ s, 0 ≤ diracVec S j s := by
    intro s
    by_cases heq : s = j
    · subst heq
      unfold diracVec
      simp
    · unfold diracVec
      simp [heq]
  have hsupp : ∀ s, 0 < diracVec S j s → Accessible S T C s := by
    intro s hpos
    by_cases heq : s = j
    · subst heq
      exact hj
    · unfold diracVec at hpos
      simp [heq] at hpos
  have hQnn : ∀ s s', 0 ≤ C'.Q s s' := fun s s' => h.Q_nonneg s s'
  have hUnn : ∀ s k, 0 ≤ C'.U s k := fun s k => h.U_nonneg s k
  have hmun : ∀ s, 0 ≤ C'.mu s := fun s => hnonneg s
  have hrow : ∀ s, (∑ s', C'.Q s s') + (∑ k, C'.U s k) = 1 :=
    fun s => h.row_sum s
  have hmusum : ∑ s, C'.mu s = 1 := by
    change ∑ s, diracVec S j s = 1
    unfold diracVec
    simp
  have hrhopro : ∀ k, IsProbabilityMeasure (C'.rho k) :=
    fun k => h.rho_prob k
  have hrhosecond : ∀ k, TerminalReachable S T C' k →
      MeasureTheory.MemLp (fun y => y) 2 (C'.rho k) := by
    intro k hk
    obtain ⟨n, s, hp⟩ := hk
    set sk : Skel S T := ⟨n, s, k⟩
    have hQnn' : ∀ ℓ : Fin n, 0 ≤ C.Q (s ℓ.castSucc) (s ℓ.succ) :=
      fun ℓ => h.Q_nonneg _ _
    have hinit : 0 ≤ diracVec S j (s 0) := hnonneg _
    have hprodQ : 0 ≤ ∏ ℓ : Fin n, C.Q (s ℓ.castSucc) (s ℓ.succ) :=
      Finset.prod_nonneg (fun ℓ _ => hQnn' ℓ)
    have hinitProd :
        0 ≤ diracVec S j (s 0) * ∏ ℓ : Fin n, C.Q (s ℓ.castSucc) (s ℓ.succ) :=
      mul_nonneg hinit hprodQ
    have hpos : 0 < skelWeight S T C.Q C.U (diracVec S j) sk := by
      have hskw : skelWeight S T C.Q C.U (diracVec S j) sk =
          (ENNReal.ofReal (diracVec S j (s 0)) *
            ∏ ℓ : Fin n, ENNReal.ofReal (C.Q (s ℓ.castSucc) (s ℓ.succ))) *
          ENNReal.ofReal (C.U (s (Fin.last n)) k) := rfl
      rw [hskw, ← ENNReal.ofReal_prod_of_nonneg (fun ℓ _ => hQnn' ℓ),
        ← ENNReal.ofReal_mul hinit,
        ← ENNReal.ofReal_mul hinitProd]
      exact ENNReal.ofReal_pos.mpr hp
    have hterm : TerminalReachable S T C sk.snd.2 :=
      terminalReachable_of_pos_skelWeight S T C (diracVec S j) hsupp sk hpos
    exact h.rho_second k hterm
  have h' : IsAbsorbingModel S T C' :=
    ⟨hQnn, hUnn, hmun, hrow, hmusum, hrhopro, hrhosecond⟩
  let P : Matrix S S ℝ :=
    Cslib.Algorithms.Lean.MarkovDecision.transitionMatrix (sspMDP S T C)
      (fun _ => ())
  have hsplit : ∀ n : ℕ, survivalProb S C.Q (diracVec S j) (0 + n) =
      ∑ x, Matrix.vecMul (diracVec S j) (P ^ 0) x * (∑ y, (P ^ n) x y) :=
    fun n => survival_split_at_time S T C (diracVec S j) 0 n
  have hsingle : ∀ n : ℕ, survivalProb S C.Q (diracVec S j) (0 + n) =
      ∑ y, (P ^ n) j y := by
    intro n
    rw [hsplit n, pow_zero, Matrix.vecMul_one]
    simp [diracVec]
  have hlim : Filter.Tendsto (fun m => ∑ y, (P ^ m) j y) Filter.atTop (nhds 0) :=
    row_mass_tendsto_zero_of_accessible S T C h habs
      (sspMDP_substochastic S T C h) j hj
  have habs' : IsAbsorbing S C'.Q C'.mu := by
    change Filter.Tendsto (survivalProb S C.Q (diracVec S j)) Filter.atTop (nhds 0)
    have heq : survivalProb S C.Q (diracVec S j) =
        (fun m => ∑ y, (P ^ m) j y) := by
      funext m
      have hm := hsingle m
      simpa [zero_add] using hm
    rw [heq]
    exact hlim
  have hlaw : episodeLaw S T C' C'.mu = episodeLaw S T C (diracVec S j) := rfl
  have hprob : MeasureTheory.IsProbabilityMeasure (episodeLaw S T C' C'.mu) :=
    episodeLaw_isProbability S T C' h' habs'
  have hprobC :
      MeasureTheory.IsProbabilityMeasure (episodeLaw S T C (diracVec S j)) := by
    rw [← hlaw]
    exact hprob
  have hlen : MeasureTheory.MemLp
      (fun ω : Episode S T => (episodeLength S T ω.1 : ℝ)) 2
      (episodeLaw S T C' C'.mu) :=
    episodeLength_memLp S T C' h' habs'
  have hret :
      MeasureTheory.MemLp (returnCoord S T) 2
        (episodeLaw S T C (diracVec S j)) :=
    returnCoord_memLp_two_supported S T C h (diracVec S j) hnonneg hsupp
  have hret' : MeasureTheory.MemLp (returnCoord S T) 2
      (episodeLaw S T C' C'.mu) := by
    rw [hlaw]
    exact hret
  have hmeas :
      Measurable (fun p : (S → ℝ) × Episode S T => pathIncrement S T p.1 p.2 i) :=
    measurable_joint_frozen_increment S T i
  have hbound : ∀ e : Episode S T,
      |pathIncrement S T v e i| ≤
        2 * ‖v‖ * (episodeLength S T e.1 : ℝ) + |returnCoord S T e| :=
    fun e => abs_frozen_increment_le S T v e i
  have hmix : MeasureTheory.MemLp (fun e : Episode S T =>
      2 * ‖v‖ * (episodeLength S T e.1 : ℝ) + |returnCoord S T e|) 2
      (episodeLaw S T C' C'.mu) := by
    have h1 := hlen.const_mul (2 * ‖v‖)
    have h2 := hret'.norm
    simp only [Real.norm_eq_abs] at h2
    exact h1.add h2
  have hmem : MeasureTheory.MemLp (pathIncrement S T v · i) 2
      (episodeLaw S T C' C'.mu) := by
    apply MeasureTheory.MemLp.mono' hmix
    · exact (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · filter_upwards with e
      rw [Real.norm_eq_abs]
      exact hbound e
  have hmemC : MeasureTheory.MemLp (pathIncrement S T v · i) 2
      (episodeLaw S T C (diracVec S j)) := by
    rw [← hlaw]
    exact hmem
  have hdrift : expectedIncrement S T C' v i =
      expectedVisits S T C' i *
        ((∑ s', C'.Q i s' * v s') + meanReward S T C' i - v i) :=
    mean_drift S T C' h' habs' v i
  have hres : ((∑ s', C'.Q i s' * v s') + meanReward S T C' i - v i) =
      ((∑ s', C.Q i s' * v s') + meanReward S T C i - v i) := rfl
  refine ⟨hprobC, hmemC, ?_⟩
  intro hzero
  have hexp : (∫ ω, pathIncrement S T v ω i ∂episodeLaw S T C (diracVec S j)) =
      expectedIncrement S T C' v i := rfl
  rw [hexp, hdrift, hres, hzero, mul_zero]

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates
