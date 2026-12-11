/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.TrackAndStopTracking
public import CSLibExt.MachineLearning.UCB.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Consistency of reward estimates under direct tracking -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/-- The vector of empirical arm means after a finite history. The value for an unobserved arm is
zero; after its first draw the value is the mean of its observed rewards.
These coordinates represent the observed per-arm averages, not the underlying population means.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 3, p. 7 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf).
The source uses the ratio for sampled arms. -/
noncomputable def empiricalArmMeans {t : ℕ} (h : History k t) (a : Fin k) : ℝ :=
  UCB.rewardSum a h / pullCount a h

/-- **Measurability of the observed mean vector.** For each finite horizon the vector of
empirical arm means, assigning zero to unobserved arms, is measurable in the observed history.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 3, p. 7 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
lemma measurable_empiricalArmMeans (n : ℕ) : Measurable (empiricalArmMeans (k := k) (t := n)) :=
  measurable_pi_iff.2 fun a ↦ (UCB.measurable_rewardSum a).div
    ((measurable_of_countable (fun m : ℕ ↦ (m : ℝ))).comp (measurable_pullCount a))

private def stackPath (f : ∀ n, History k n → Fin k) (x : ℕ → Fin k → ℝ) : Trajectory k :=
  fun i ↦ detRun f x (i + 1) (Fin.last i)

private lemma stackPath_measurable {f : ∀ n, History k n → Fin k} (hf : ∀ n, Measurable (f n)) :
    Measurable (stackPath f) := measurable_pi_iff.2 fun i ↦
  (measurable_pi_apply (Fin.last i)).comp (measurable_detRun hf (i+1))

private lemma prefix_stackPath (f : ∀ n, History k n → Fin k) (x : ℕ → Fin k → ℝ) (n : ℕ) :
    Trajectory.prefix n (stackPath f x) = detRun f x n := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext i; induction i using Fin.lastCases with
    | last => rfl
    | cast i => simpa [detRun_succ, Trajectory.prefix] using congrFun ih i

private lemma law_eq_of_prefix (P Q : Measure (Trajectory k)) [IsProbabilityMeasure P]
    (h : ∀ n, P.map (Trajectory.prefix n) = Q.map (Trajectory.prefix n)) : P = Q := by
  let F (I : Finset ℕ) := P.map (I.restrict (π := fun _ : ℕ ↦ Fin k × ℝ))
  have hf : IsProjectiveLimit (α := fun _ : ℕ ↦ Fin k × ℝ) P F := fun _ ↦ rfl
  apply hf.unique
  intro I
  let n := I.sup id + 1
  let take (v : History k n) (i : I) := v ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
  have mt : Measurable take := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  change Q.map (take ∘ Trajectory.prefix n) = P.map (take ∘ Trajectory.prefix n)
  rw [← Measure.map_map mt (Trajectory.measurable_prefix n),
    ← Measure.map_map mt (Trajectory.measurable_prefix n), h]

private lemma map_stackPath (ν : StochasticBandit k) (π : Policy k) (f : ∀ n, History k n → Fin k)
    (hf : ∀ n, Measurable (f n)) (hπ : ∀ n, π.kernel n = Kernel.deterministic (f n) (hf n)) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).map (stackPath f) = trajectoryLaw ν π := by
  let M := Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law
  have : IsProbabilityMeasure (M.map (stackPath f)) :=
    (Measure.isProbabilityMeasure_map_iff (stackPath_measurable hf).aemeasurable).2 inferInstance
  apply law_eq_of_prefix (M.map (stackPath f)) _; intro n
  rw [Measure.map_map (Trajectory.measurable_prefix _) (stackPath_measurable hf),
    map_prefix_trajectoryLaw, ← map_snd_rewardStackLaw ν π,
    rewardStackLaw_eq_map_detRun ν π hf hπ, Measure.map_map measurable_snd
      (show Measurable (fun x ↦ (x, detRun f x n)) from
        measurable_id.prodMk (measurable_detRun hf n))]
  congr 1; funext x; exact prefix_stackPath f x n

/-- **Empirical means under direct tracking.** For integrable reward laws on $k>0$ arms, a
measurable direct-tracking policy with square-root forced exploration has, almost surely,
empirical means converging simultaneously to the true arm means. This holds for every measurable
sequence of target allocations, even when the targets do not converge.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Proposition 9 (PDF p. 8) and its proof in Appendix B.3 (PDF p. 24).
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
theorem ae_dTracking_empiricalArmMeans_tendsto [NeZero k] (ν : StochasticBandit k)
    (hν : ν.HasFiniteMeans) (w : ∀ n, History k n → PMF (Fin k))
    (hw : ∀ n a, Measurable fun h ↦ (w n h a).toReal) :
    ∀ᵐ ω ∂trajectoryLaw ν (dTrackingPolicy w hw), ∀ a,
      Tendsto (fun n ↦ empiricalArmMeans (Trajectory.prefix n ω) a) atTop (𝓝 (ν.mean a)) := by
  let π := dTrackingPolicy w hw
  let f (n : ℕ) (h : History k n) := dTrackingArm n (fun a ↦ pullCount a h) (w n h)
  have hf n : Measurable (f n) := measurable_dTrackingArm w hw n
  let M := Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law
  have law : M.map (stackPath f) = trajectoryLaw ν π := map_stackPath ν π f hf (fun _ ↦ rfl)
  have diverge := ae_dTracking_pullCount_atTop ν w hw
  change ∀ᵐ ω ∂trajectoryLaw ν π, _ at diverge
  rw [← law] at diverge
  have force := ae_of_ae_map (stackPath_measurable hf).aemeasurable diverge
  change ∀ᵐ ω ∂trajectoryLaw ν π, _
  rw [← law, ae_all_iff]; intro a
  let X (j : ℕ) (x : ℕ → Fin k → ℝ) := x j a
  have hm j : Measurable (X j) := (measurable_pi_apply a).comp (measurable_pi_apply j)
  have hi j : IdentDistrib (X j) id M (ν.law a) :=
    ⟨(hm j).aemeasurable, measurable_id.aemeasurable, by
      rw [Measure.map_id]; exact map_stack_apply ν j a⟩
  have S := strong_law_ae_real X ((hi 0).integrable_iff.2 (hν a))
    (fun i j hij ↦ (iIndepFun_stack ν).indepFun
      (show (i,a) ≠ (j,a) from fun h ↦ hij (Prod.mk.inj h).1))
    (fun j ↦ (hi j).trans (hi 0).symm)
  have eqmean : ∫ x, X 0 x ∂M = ν.mean a := (hi 0).integral_eq
  rw [eqmean] at S
  have mE : MeasurableSet {ω : Trajectory k | Tendsto
      (fun n ↦ empiricalArmMeans (Trajectory.prefix n ω) a) atTop (𝓝 (ν.mean a))} :=
    measurableSet_tendsto _ fun n ↦ (measurable_pi_apply a).comp
      ((measurable_empiricalArmMeans n).comp (Trajectory.measurable_prefix n))
  apply (ae_map_iff (stackPath_measurable hf).aemeasurable mE).2
  filter_upwards [S,force] with x hx hx'
  have res := hx.comp (hx' a)
  simpa only [Function.comp_def, prefix_stackPath, empiricalArmMeans, UCB.rewardSum_detRun, X]
    using res

/-- **Tracking a continuous allocation from empirical means.** Let $W$ assign a probability vector
to every real mean vector for $k>0$ arms and use it as the direct-tracking target.
If its coordinate maps are measurable and continuous at the true mean vector of the integrable
arm laws, the resulting
empirical sampling proportions converge almost surely to $W(\mu)$, where $\mu$ is the vector of
true arm means.
The map need not be continuous at ties or boundary estimates away from the true means.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Proposition 9 (PDF p. 8) and its proof in Appendix B.3 (PDF p. 24).
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
theorem ae_dTracking_plugin_proportions_tendsto [NeZero k] (ν : StochasticBandit k)
    (hν : ν.HasFiniteMeans) (W : (Fin k → ℝ) → PMF (Fin k))
    (hW : ∀ a, Measurable fun m ↦ (W m a).toReal)
    (hc : ∀ a, ContinuousAt (fun m ↦ (W m a).toReal) ν.mean) :
    ∀ᵐ ω ∂trajectoryLaw ν (dTrackingPolicy (fun _ h ↦ W (empiricalArmMeans h))
      (fun n a ↦ (hW a).comp (measurable_empiricalArmMeans n))), ∀ a,
      Tendsto (fun n ↦ (pullCount a (Trajectory.prefix n ω) : ℝ) / n) atTop
        (𝓝 (W ν.mean a).toReal) := by
  apply ae_dTracking_proportions_tendsto
  filter_upwards [ae_dTracking_empiricalArmMeans_tendsto ν hν _
    (fun n a ↦ (hW a).comp (measurable_empiricalArmMeans n))] with ω hω a
  exact (hc a).tendsto.comp (tendsto_pi_nhds.2 hω)

end Cslib.MachineLearning.Bandit
