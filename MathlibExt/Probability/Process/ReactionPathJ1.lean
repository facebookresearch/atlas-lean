/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Sequential J1 convergence of real vector paths -/

@[expose] public section

-- Keep the names of the path data used by the local reaction-path coupling statement.
namespace WantedExt.Biology.LocalCommonReactionPathWanted

open MeasureTheory Filter Set
open scoped NNReal Topology

/-- Càdlàg paths in `ℝ^d` on the nonnegative half-line. -/
structure ReactionPath (d : ℕ) where
  /-- The path as a function of time. -/
  toFun : ℝ≥0 → Fin d → ℝ
  /-- Right continuity and existence of left limits. -/
  cadlag : IsCadlag toFun

instance (d : ℕ) : CoeFun (ReactionPath d) (fun _ => ℝ≥0 → Fin d → ℝ) :=
  ⟨ReactionPath.toFun⟩

-- Right continuity suffices at the left endpoint of the time half-line.
lemma ReactionPath.continuousAt_zero {d : ℕ} (x : ReactionPath d) : ContinuousAt x.toFun 0 := by
  have h := (isRightContinuous_iff_continuousWithinAt_Ici.mp x.cadlag.isRightContinuous) 0
  have he : Ici (0 : ℝ≥0) = univ := by ext t; simp
  rwa [he, continuousWithinAt_univ] at h

/-- The standard sequential criterion for infinite-horizon J1 convergence: on every
positive compact horizon where the limit is continuous, increasing time changes converge
uniformly to the identity and the time-changed paths converge uniformly to the limit.
See Billingsley, *Convergence of Probability Measures*, second edition, §§12 and 16. -/
def J1Converges (d : ℕ) (u : ℕ → ReactionPath d) (x : ReactionPath d) : Prop :=
  ∀ T : ℝ≥0, 0 < T → ContinuousAt x.toFun T →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ γ : Icc (0 : ℝ≥0) T ≃o Icc (0 : ℝ≥0) T,
        (∀ t, |((γ t : ℝ≥0) : ℝ) - ((t : ℝ≥0) : ℝ)| < ε) ∧
        (∀ t, dist (u n (γ t)) (x t) < ε)

/-- The J1 topology specified by its sequentially open sets. The usual Skorokhod
topology is metrizable, so its open sets are determined by the sequential criterion
`J1Converges`. A single time change acts on all spatial coordinates of a vector path. -/
instance (d : ℕ) : TopologicalSpace (ReactionPath d) :=
  TopologicalSpace.generateFrom {U | ∀ u x, J1Converges d u x → x ∈ U →
    ∀ᶠ n in atTop, u n ∈ U}

instance (d : ℕ) : MeasurableSpace (ReactionPath d) := borel _

instance (d : ℕ) : BorelSpace (ReactionPath d) := ⟨rfl⟩

-- Every test used to generate the topology is eventually satisfied by such a sequence.
lemma J1Converges.tendsto {d : ℕ} {u : ℕ → ReactionPath d} {x : ReactionPath d}
    (h : J1Converges d u x) : Tendsto u atTop (𝓝 x) := by
  change @Tendsto _ _ u atTop
    (@nhds _ (TopologicalSpace.generateFrom
      {U | ∀ u x, J1Converges d u x → x ∈ U → ∀ᶠ n in atTop, u n ∈ U}) x)
  exact TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr (fun _ hU hx ↦ hU _ _ h hx)

end WantedExt.Biology.LocalCommonReactionPathWanted

namespace ProbabilityTheory.ReactionTimeChange

open Filter MeasureTheory Set Topology
open WantedExt.Biology.LocalCommonReactionPathWanted
open scoped NNReal Topology

-- The grid's maximum sampling lag on its finite horizon.
noncomputable def gridDelay (k : ℕ) : ℝ≥0 := 1 / ((k : ℝ≥0) + 1)

lemma gridDelay_pos (k : ℕ) : 0 < gridDelay k := by unfold gridDelay; positivity

lemma tendsto_gridDelay : Tendsto (fun k ↦ (gridDelay k : ℝ)) atTop (𝓝 0) := by
  simpa only [gridDelay, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

-- The product topology uses separate changes of time, one for each vector path.
lemma tendsto_pair_of_j1 {d : ℕ} {u v : ℕ → ReactionPath d} {x y : ReactionPath d}
    (hu : J1Converges d u x) (hv : J1Converges d v y) :
    Tendsto (fun n ↦ (u n, v n)) atTop (𝓝 (x, y)) :=
  hu.tendsto.prodMk_nhds hv.tendsto

/-- **Convergence by exact retiming.** Let $X_n,X$ be $\mathbb R^d$-valued càdlàg paths on
the nonnegative half-line, and let $e_n\to 0$ be real. For every $T>0$ at which $X$ is
continuous, assume that for all sufficiently large $n$ there is an increasing bijection
$\gamma_n:[0,T]\to[0,T]$ such that $|\gamma_n(t)-t|\leq e_n$ and
$X_n(\gamma_n(t))=X(t)$ for every $t\in[0,T]$. Then $X_n$ converges to $X$ in the
sequential J1 criterion.

Source: derived here by taking zero spatial error in the J1 criterion. -/
theorem j1Converges_of_exact_retiming {d : ℕ} {u : ℕ → ReactionPath d} {x : ReactionPath d}
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ T : ℝ≥0, 0 < T → ContinuousAt x.toFun T → ∀ᶠ n in atTop,
      ∃ γ : Icc (0 : ℝ≥0) T ≃o Icc 0 T,
        (∀ t, |((γ t : ℝ≥0) : ℝ) - ((t : ℝ≥0) : ℝ)| ≤ e n) ∧
        (∀ t, u n (γ t) = x t)) : J1Converges d u x := by
  intro T hT hc ε hε
  filter_upwards [h T hT hc, he.eventually (eventually_lt_nhds hε)] with n hn hsmall
  obtain ⟨γ, hd, hp⟩ := hn
  refine ⟨γ, fun t ↦ (hd t).trans_lt hsmall, fun t ↦ ?_⟩
  rw [hp, dist_self]
  exact hε

-- Bounded path tests under almost-sure componentwise J1 convergence. On a common probability
-- space, let two measurable paths in $\mathbb R^d$ converge almost surely in the sequential J1
-- criterion, separately in each component. Assume the product σ-algebra contains its open sets.
-- The expected value of every bounded continuous real test of the pair converges to its expected
-- value on the limiting pair.
--
-- Source: derived here by continuity in the product topology and dominated convergence.
theorem tendsto_integral_of_ae_componentwise_j1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [OpensMeasurableSpace (ReactionPath d × ReactionPath d)]
    {u v : ℕ → Ω → ReactionPath d} {x y : Ω → ReactionPath d}
    (hu : ∀ n, Measurable (u n)) (hv : ∀ n, Measurable (v n))
    (h : ∀ᵐ ω ∂P, J1Converges d (fun n ↦ u n ω) (x ω) ∧
      J1Converges d (fun n ↦ v n ω) (y ω))
    {f : ReactionPath d × ReactionPath d → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ p, |f p| ≤ C) :
    Tendsto (fun n ↦ ∫ ω, f (u n ω, v n ω) ∂P) atTop (𝓝 (∫ ω, f (x ω, y ω) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun n ↦ (hf.measurable.comp ((hu n).prodMk (hv n))).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ ?_) ?_
  · simpa only [Real.norm_eq_abs] using hC (u n ω, v n ω)
  · filter_upwards [h] with ω hω
    exact (hf.tendsto (x ω, y ω)).comp (tendsto_pair_of_j1 hω.1 hω.2)

end ProbabilityTheory.ReactionTimeChange
