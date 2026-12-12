/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovChain.UniformHitting
public import MathlibExt.Probability.MarkovChainConstruction
public import Mathlib.Probability.Distributions.Uniform
import MathlibExt.Probability.MarkovChainPathMeasure
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.Continuity

/-! # Hitting events on the path space of a uniform walk -/

@[expose] public section

namespace Finset

open MeasureTheory ProbabilityTheory Relation Filter
open MathlibExt.Probability.MarkovChainConstruction
open MathlibExt.Probability.MarkovChainPath (shiftPath measurable_shiftPath)
open scoped BigOperators ENNReal Topology

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]

open Classical in
/-- On a discrete measurable space, the kernel for the finite successor sets `s` assigns mass
`1 / |s x|` to each element of a nonempty `s x` and zero elsewhere. If `s x` is empty, the
next state is `x` with probability one.

Sources:
L. Calzone et al., Methods, “Boolean formalism, synchronous vs. asynchronous strategy”,
https://doi.org/10.1371/journal.pcbi.1000702 (uniform arc weights); sinks are held fixed here. -/
noncomputable def uniformWalkKernel (s : V → Finset V) : Kernel V V where
  toFun x := if (s x).Nonempty then Measure.uniformOfFinset (s x) else Measure.dirac x
  measurable' := Measurable.of_discrete

/-- For finite successor sets `s` on a discrete measurable space, the uniform walk (holding at
sinks) has transition probabilities summing to one at every state.

Sources:
L. Calzone et al., Methods, https://doi.org/10.1371/journal.pcbi.1000702; normalization derived
here, with the point-mass convention for sinks. -/
instance instIsMarkovKernelUniformWalkKernel (s : V → Finset V) :
    IsMarkovKernel (uniformWalkKernel s) where
  isProbabilityMeasure x := by
    classical
    change IsProbabilityMeasure (if (s x).Nonempty then _ else Measure.dirac x)
    split_ifs with h
    · constructor
      simpa [Measure.uniformOfFinset_apply] using
        (ENNReal.div_self (a := ((s x).card : ℝ≥0∞)) (by exact_mod_cast h.card_ne_zero) (by simp))
    · infer_instance

private noncomputable abbrev law (s : V → Finset V) (x : V) :=
  markovChainMeasure (uniformWalkKernel s) (Measure.dirac x)

private theorem starts (s : V → Finset V) (x : V) : ∀ᵐ ω ∂law s x, ω 0 = x :=
  (HasLaw.mk (measurable_pi_apply 0).aemeasurable
    (markovChainMeasure_initial_distribution _ (Measure.dirac x))).ae_eq_of_dirac

-- Split off the first transition of the canonical path law, then restart at its endpoint.
private theorem shift_law (s : V → Finset V) (x : V) {E : Set (ℕ → V)} (hE : MeasurableSet E) :
    law s x (shiftPath 1 ⁻¹' E) = ∫⁻ y, law s y E ∂(uniformWalkKernel s x) := by
  let κ := uniformWalkKernel s
  let K := markovLiftKernel κ
  let u : (i : Iic (0 : ℕ)) → V := fun _ => x
  let last : ((i : Iic (1 : ℕ)) → V) → V := fun z => z ⟨1, mem_Iic.2 le_rfl⟩
  have ml : Measurable last := measurable_pi_apply _
  have restart (z : (i : Iic (1 : ℕ)) → V) :
      Kernel.traj K 1 z (shiftPath 1 ⁻¹' E) = law s (last z) E := by
    rw [← Measure.map_apply (measurable_shiftPath 1) hE,
      MathlibExt.Probability.MarkovChainPath.traj_map_shiftPath_eq κ z]
    exact congrArg (fun μ : Measure (ℕ → V) => μ E)
      (MathlibExt.Probability.MarkovChainPath.MarkovChainPathMeasure_dirac_eq_traj κ z).symm
  have marginal : ((Kernel.partialTraj (X := fun _ => V) K 0 1) u).map last = κ x := by
    rw [← Kernel.map_apply _ ml]
    exact congrArg (fun k => (k : Kernel ((i : Iic (0 : ℕ)) → V) V) u)
      (Kernel.map_partialTraj_succ_self (X := fun _ => V) (κ := K) 0)
  rw [show law s x = Kernel.traj (X := fun _ => V) K 0 u from
    MathlibExt.Probability.MarkovChainPath.MarkovChainPathMeasure_dirac_eq_traj κ u,
    ← Kernel.traj_comp_partialTraj (X := fun _ => V) (κ := K) (Nat.zero_le 1),
    Kernel.comp_apply' _ _ _ (measurable_shiftPath 1 hE)]
  simp_rw [restart]
  rw [← marginal, lintegral_map (Measurable.of_discrete : Measurable (fun y => law s y E)) ml]

private def hits (B : Set V) (t : ℕ) : Set (ℕ → V) := {ω | ∃ k ≤ t, ω k ∈ B}

private theorem meas_hits (B : Set V) (t : ℕ) : MeasurableSet (hits B t) := by
  have : hits B t = ⋃ k, ⋃ (_ : k ≤ t), (fun ω : ℕ → V => ω k) ⁻¹' B := by
    ext ω; simp [hits]
  rw [this]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    measurable_pi_apply k (MeasurableSet.of_discrete : MeasurableSet B)

/-- On a discrete measurable space with finite successor sets `s`, let the walk start at `x`,
choose uniformly among successors, and hold at sinks. For any target `B` and deadline `t`, the
probability on infinite paths of visiting `B` at some time `k ≤ t` equals `uniformHitBy s B t x`.
Time zero counts, and the target need not be closed under transitions.

Sources:
L. Calzone et al., Methods, https://doi.org/10.1371/journal.pcbi.1000702 (uniform arc weights);
path-measure identity derived here by conditioning on the first step. -/
theorem measureReal_hitBy_uniformWalk (s : V → Finset V) (B : Set V) (t : ℕ) (x : V) :
    (markovChainMeasure (uniformWalkKernel s) (Measure.dirac x)).real
      {ω | ∃ k ≤ t, ω k ∈ B} = uniformHitBy s B t x := by
  classical
  change (law s x (hits B t)).toReal = _
  have at_target {y : V} (hy : y ∈ B) (k : ℕ) :
      (law s y (hits B k)).toReal = uniformHitBy s B k y := by
    have full : law s y (hits B k) = 1 := by
      apply (mem_ae_iff_prob_eq_one (meas_hits B k)).1
      filter_upwards [starts s y] with ω hω using ⟨0, Nat.zero_le _, hω.symm ▸ hy⟩
    rw [full]
    cases k <;> simp [uniformHitBy, hy]
  induction t generalizing x with
  | zero =>
      by_cases hx : x ∈ B
      · exact at_target hx 0
      have no : law s x (hits B 0) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [starts s x] with ω hω
        simpa [hits, hω] using hx
      simp [no, uniformHitBy, hx]
  | succ t ih =>
      by_cases hx : x ∈ B
      · exact at_target hx _
      have eq : law s x (hits B (t + 1)) = law s x (shiftPath 1 ⁻¹' hits B t) := by
        apply measure_congr
        filter_upwards [starts s x] with ω hω
        change (∃ k ≤ t + 1, ω k ∈ B) ↔ ∃ k ≤ t, ω (1 + k) ∈ B
        constructor
        · rintro ⟨_ | k, hk, h⟩
          · exact (hx (hω ▸ h)).elim
          · exact ⟨k, by omega, by simpa [Nat.add_comm] using h⟩
        · rintro ⟨k, hk, h⟩
          exact ⟨1 + k, by omega, h⟩
      rw [eq, shift_law s x (meas_hits B t)]
      change (∫⁻ y, law s y (hits B t) ∂(if (s x).Nonempty then
        Measure.uniformOfFinset (s x) else Measure.dirac x)).toReal = _
      by_cases hs : (s x).Nonempty
      · simp only [ite_eq_left hs, Measure.uniformOfFinset, lintegral_finsetSum_measure,
          lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← Finset.mul_sum,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), ih,
          uniformHitBy, ite_eq_right hx, expect_eq_sum_div_card, div_eq_mul_inv]
        exact mul_comm ..
      · have he := not_nonempty_iff_eq_empty.mp hs
        rw [ite_eq_right hs, lintegral_dirac, ih x]
        cases t <;> simp [uniformHitBy, hx, he]

/-- For a finite discrete vertex space, finite successor sets `s`, and a target `B` reachable
by a finite path (possibly empty) from every vertex, the uniform walk started at any `x` visits
`B` at some finite time almost surely. At a vertex without successors the walk holds there.

Sources:
L. Calzone et al., Methods, https://doi.org/10.1371/journal.pcbi.1000702 (uniform arc weights);
almost-sure entry derived here by continuity from below on the canonical trajectory space. -/
theorem ae_hit_uniformWalk [Finite V] (s : V → Finset V) (B : Set V)
    (reach : ∀ v, ∃ b ∈ B, ReflTransGen (fun i j => j ∈ s i) v b) (x : V) :
    ∀ᵐ ω ∂markovChainMeasure (uniformWalkKernel s) (Measure.dirac x), ∃ k, ω k ∈ B := by
  have inc : Monotone (hits B) := fun _ _ h _ ⟨k, hk, hB⟩ => ⟨k, hk.trans h, hB⟩
  have union : {ω : ℕ → V | ∃ k, ω k ∈ B} = ⋃ t, hits B t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hits]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩
  change {ω : ℕ → V | ∃ k, ω k ∈ B} ∈ ae (law s x)
  rw [union, mem_ae_iff_prob_eq_one (MeasurableSet.iUnion (meas_hits B))]
  have eq (t : ℕ) : ENNReal.ofReal (uniformHitBy s B t x) = law s x (hits B t) := by
    change ENNReal.ofReal (uniformHitBy s B t x) = law s x {ω | ∃ k ≤ t, ω k ∈ B}
    rw [← measureReal_hitBy_uniformWalk, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact tendsto_nhds_unique (tendsto_measure_iUnion_atTop inc) (by
    simpa only [Function.comp_def, eq, ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal (tendsto_uniformHitBy_one s B reach x))

end Finset
