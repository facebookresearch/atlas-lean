/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.StoppedChangeOfMeasure
public import CSLibExt.MachineLearning.Bandit.RegretDecomposition
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Horizon-indexed alternating explore-then-commit experiments

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
NeurIPS 2016, §2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit.GaussianCommitComparison

noncomputable def gaussianArms (μ : Fin 2 → ℝ) : StochasticBandit 2 :=
  ⟨fun a ↦ gaussianReal (μ a) 1, fun _ ↦ inferInstance⟩

def alternatingArm (j : ℕ) : Fin 2 := if j % 2 = 0 then 0 else 1

/-- **Alternating explore-then-commit experiment.** A horizon $T$ experiment consists of a common
policy, a stopping time $\tau$ for the observed arm–reward filtration, and a decision measurable
at $\tau$. A finite stopping time has even value; an infinite value means no commitment. Under
every two-arm unit-variance Gaussian environment, almost surely the policy alternates arms zero and
one before $\tau$ and pulls the decision arm subsequently, through the horizon. Neither stopping
nor decision has the unknown means as input.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
NeurIPS 2016, §2, definition of an ETC strategy. -/
structure AlternatingExperiment (T : ℕ) where
  policy : Policy 2
  stop : Trajectory 2 → WithTop ℕ
  stopping : IsStoppingTime (observationFiltration 2) stop
  even_stop : ∀ ω (n : ℕ), stop ω = n → Even n
  decision : Trajectory 2 → Fin 2
  measurable_decision : Measurable[stopping.measurableSpace] decision
  follows : ∀ μ, ∀ᵐ ω ∂trajectoryLaw (gaussianArms μ) policy, ∀ j < T,
    (ω j).1 = if (j : WithTop ℕ) < stop ω then alternatingArm j else decision ω

private abbrev pc (i : Fin 2) (ω : Trajectory 2) (n : ℕ) :=
  pullCount i (Trajectory.prefix n ω)

private lemma pc_succ (i : Fin 2) (ω : Trajectory 2) (n : ℕ) :
    pc i ω (n+1) = pc i ω n + if (ω n).1 = i then 1 else 0 := by
  simp only [pc, pullCount_eq_sum, Trajectory.prefix, Fin.sum_univ_castSucc]
  rfl

private lemma pc_mono (i : Fin 2) (ω : Trajectory 2) : Monotone (pc i ω) :=
  monotone_nat_of_le_succ (fun n ↦ by rw [pc_succ]; omega)

private lemma pc_alternate (ω : Trajectory 2) (i : Fin 2) (q : ℕ)
    (h : ∀ j < 2 * q, (ω j).1 = alternatingArm j) : pc i ω (2*q) = q := by
  induction q with
  | zero => simp [pc, pullCount]
  | succ q ih =>
    rw [Nat.mul_succ] at h ⊢
    rw [pc_succ, pc_succ, ih (fun j hj ↦ h j (by omega)), h _ (by omega), h _ (by omega)]
    fin_cases i <;> simp [alternatingArm, Nat.add_mod]

private lemma pc_committed {ω : Trajectory 2} {i : Fin 2} {t T : ℕ} (ht : t ≤ T)
    (h : ∀ j, t ≤ j → j < T → (ω j).1 = i) : T-t ≤ pc i ω T := by
  have aux (l : ℕ) (hl : t+l ≤ T) : l ≤ pc i ω (t+l) := by
    induction l with
    | zero => exact Nat.zero_le _
    | succ l ih =>
      rw [← Nat.add_assoc, pc_succ, h (t+l) (by omega) (by omega), ite_eq_left rfl]
      exact Nat.succ_le_succ (ih (by omega))
  simpa [Nat.add_sub_of_le ht] using aux (T-t) (by omega)

namespace AlternatingExperiment

variable {T : ℕ} (x : AlternatingExperiment T)

noncomputable def capStop (ω : Trajectory 2) : WithTop ℕ := min (x.stop ω) (↑(2*(T/4)) : WithTop ℕ)

theorem isStopping_capStop : IsStoppingTime (observationFiltration 2) x.capStop :=
  x.stopping.min_const _

def earlyCommit (i : Fin 2) : Set (Trajectory 2) :=
  {ω | x.decision ω = i} ∩ {ω | x.stop ω ≤ ↑(2*(T/4))}

theorem measurable_earlyCommit (i : Fin 2) :
    MeasurableSet[x.isStopping_capStop.measurableSpace] (x.earlyCommit i) :=
  x.stopping.measurableSet_inter_le (isStoppingTime_const _ (2*(T/4))) _
    (x.measurable_decision (measurableSet_singleton i))

theorem le_total_of_early (μ : Fin 2 → ℝ) (i : Fin 2) :
    ∀ᵐ ω ∂trajectoryLaw (gaussianArms μ) x.policy, ω ∈ x.earlyCommit i →
      T/4 ≤ pullCount i (Trajectory.prefix T ω) := by
  filter_upwards [x.follows μ] with ω hw hE
  obtain ⟨hi, hτ⟩ := hE
  have h := pc_committed (i := i) (t := 2*(T/4)) (T := T) (by omega) (ω := ω) (by
    intro j hj hjT
    have hle : x.stop ω ≤ (j : WithTop ℕ) := hτ.trans (by exact_mod_cast hj)
    rw [hw _ hjT, ite_eq_right (not_lt.mpr hle)]; exact hi)
  exact (show T/4 ≤ T-2*(T/4) by omega).trans h

theorem le_total_of_not_early (μ : Fin 2 → ℝ) {a i : Fin 2} (hai : a ≠ i) :
    ∀ᵐ ω ∂trajectoryLaw (gaussianArms μ) x.policy, ω ∉ x.earlyCommit i →
      T/4 ≤ pullCount a (Trajectory.prefix T ω) := by
  filter_upwards [x.follows μ, x.le_total_of_early μ a] with ω hw hfirst hE
  by_cases hc : x.stop ω ≤ ↑(2*(T/4))
  · have hi : x.decision ω ≠ i := fun hi ↦ hE ⟨hi, hc⟩
    have ha : x.decision ω = a := by
      have hd : ∀ j : Fin 2, j = a ∨ j = i := by
        intro j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp_all
      exact (hd _).resolve_right hi
    exact hfirst ⟨ha, hc⟩
  · have hpc := pc_alternate ω a (T/4) (by
      intro j hj
      have hj' : (j : WithTop ℕ) < ↑(2*(T/4)) := by exact_mod_cast hj
      rw [hw j (by omega), ite_eq_left (hj'.trans (lt_of_not_ge hc))])
    exact hpc ▸ pc_mono a ω (show 2*(T/4) ≤ T by omega)

theorem stoppedPullCount_cap_le (μ : Fin 2 → ℝ) (i j : Fin 2) :
    ∀ᵐ ω ∂trajectoryLaw (gaussianArms μ) x.policy,
      stoppedPullCount x.capStop j ω ≤ (pullCount i (Trajectory.prefix T ω) : ℝ≥0∞) := by
  filter_upwards [x.follows μ] with ω hw
  have hex : ∃ q : ℕ, x.capStop ω = ↑(2*q) ∧ 2*q ≤ T := by
    by_cases hτ : x.stop ω ≤ ↑(2*(T/4))
    · have hfin : x.stop ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτ
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
      obtain ⟨q, hq⟩ := x.even_stop ω n hn.symm
      have hn' : n ≤ 2*(T/4) := WithTop.coe_le_coe.mp (hn.le.trans hτ)
      refine ⟨q, (min_eq_left hτ).trans (hn.symm.trans ?_), by omega⟩
      exact congrArg (fun l : ℕ ↦ (l : WithTop ℕ)) (show n = 2*q by omega)
    · exact ⟨T/4, min_eq_right (le_of_not_ge hτ), by omega⟩
  obtain ⟨q, hq, hT⟩ := hex
  have hp (l : Fin 2) : pc l ω (2*q) = q := pc_alternate ω l q (by
    intro r hr
    have hrs : (r : WithTop ℕ) < x.stop ω :=
      (show (r : WithTop ℕ) < ↑(2*q) by exact_mod_cast hr).trans_le
        (hq ▸ (min_le_left (x.stop ω) (↑(2*(T/4)) : WithTop ℕ)))
    rw [hw r (by omega), ite_eq_left hrs])
  rw [stoppedPullCount_of_eq hq]
  exact_mod_cast (hp j).le.trans ((hp i).ge.trans (pc_mono i ω hT))

end AlternatingExperiment

end Cslib.MachineLearning.Bandit.GaussianCommitComparison
