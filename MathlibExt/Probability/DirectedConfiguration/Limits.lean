/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import MathlibExt.Probability.DirectedConfiguration.Matching
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

/-!
# Limit laws for coalescence and two-color consensus

The variable at coordinate `i` is the exponential holding time with `i + 2` particles.
The initial run of equal colors has positive geometric length; it is independent of
these holding times. Only levels *strictly above* that run length contribute.

Source: Avena, Capannoli, Hazra and Quattropani, arXiv:2308.01832v2, (2.12), (2.16)–(2.17).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace DirectedConfiguration

/-- Exponential probability law with positive rate. -/
noncomputable def exponentialLaw (r : ℝ) (hr : 0 < r) : ProbabilityMeasure ℝ :=
  ⟨expMeasure r, isProbabilityMeasure_expMeasure hr⟩

/-- Independent holding times: coordinate `i` has rate `choose (i + 2) 2`. -/
noncomputable def holdingTimesLaw : ProbabilityMeasure (ℕ → ℝ) := by
  let rates (i : ℕ) := exponentialLaw ((i + 2).choose 2)
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  exact ⟨Measure.infinitePi fun i => (rates i : Measure ℝ), inferInstance⟩

/-- The `i`-th holding time really has the exponential marginal with rate `choose (i+2) 2`. -/
theorem holdingTimesLaw_marginal (i : ℕ) :
    (holdingTimesLaw : Measure (ℕ → ℝ)).map (fun z => z i) = expMeasure ((i + 2).choose 2) := by
  let r (j : ℕ) := exponentialLaw ((j + 2).choose 2) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  exact Measure.infinitePi_map_eval (fun j => (r j : Measure ℝ)) i

/-- Independence is under the same product law as the exponential marginals. -/
theorem holdingTimesLaw_independent :
    iIndepFun (fun (i : ℕ) (z : ℕ → ℝ) => z i) (holdingTimesLaw : Measure (ℕ → ℝ)) := by
  let r (j : ℕ) := exponentialLaw ((j + 2).choose 2) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  exact iIndepFun_infinitePi (P := fun j => (r j : Measure ℝ)) (X := fun _ x => x)
    (fun _ => measurable_id)

/-- Hold at precisely the levels `k > K`, where coordinate `i` corresponds to `k = i + 2`. -/
noncomputable def holdingTail (K : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑' i, if K < i + 2 then z i else 0

/-- The strict tail is a measurable observation of the independent coordinates, jointly
with the discrete cutoff. -/
theorem measurable_holdingTail : Measurable fun z : ℕ × (ℕ → ℝ) => holdingTail z.1 z.2 := by
  unfold holdingTail
  apply Measurable.tsum
  intro i
  apply Measurable.ite _ ((measurable_pi_apply i).comp measurable_snd) measurable_const
  exact measurable_fst (Set.to_countable {k : ℕ | k < i + 2}).measurableSet

/-- The Kingman coalescence-time law, the sum over all levels starting with two. -/
noncomputable def coalescenceLimit : ProbabilityMeasure ℝ := holdingTimesLaw.map (holdingTail 1)

/-- Law of the initial monochromatic run for a bias strictly between zero and one.
Given its first bit, it has distribution `1 + Geom₀(1-u)` if true, `1 + Geom₀(u)` if false.
`Geom₀` counts failures before success. -/
noncomputable def cutoffLaw (bias : Set.Ioo (0 : ℝ) 1) : ProbabilityMeasure ℕ :=
  let u : unitInterval := ⟨bias.1, bias.2.1.le, bias.2.2.le⟩
  let bit : ProbabilityMeasure Bool := ⟨bernoulliMeasure true false u, inferInstance⟩
  let failures (p : unitInterval) : ProbabilityMeasure ℕ := ⟨geometricMeasure p, inferInstance⟩
  (bit.prod ((failures (unitInterval.symm u)).prod (failures u))).map
    fun (z : Bool × ℕ × ℕ) => (if z.1 then z.2.1 else z.2.2) + 1

/-- The probability that the initial run has length one: the first two bits differ.
This evaluates the cutoff distribution itself, including the coupling between the first
bit and the success parameter of the selected geometric distribution. -/
theorem cutoffLaw_one (bias : Set.Ioo (0 : ℝ) 1) :
    (cutoffLaw bias : Measure ℕ).real {1} = 2 * bias.1 * (1 - bias.1) := by
  let u : unitInterval := ⟨bias.1, bias.2.1.le, bias.2.2.le⟩
  let select := fun (z : Bool × ℕ × ℕ) => (if z.1 then z.2.1 else z.2.2) + 1
  let a : Set (Bool × ℕ × ℕ) := {true} ×ˢ ({0} ×ˢ Set.univ)
  let b : Set (Bool × ℕ × ℕ) := {false} ×ˢ (Set.univ ×ˢ {0})
  have event : select ⁻¹' {1} = a ∪ b := by
    ext ⟨bit, x, y⟩; cases bit <;> simp [select, a, b]
  have disj : Disjoint a b := by
    apply Set.disjoint_left.mpr
    rintro ⟨bit, x, y⟩ ha hb; cases bit <;> simp_all [a, b]
  have hu : u ≠ 0 := fun h => (ne_of_gt bias.2.1) (congrArg Subtype.val h)
  have hv : unitInterval.symm u ≠ 0 := by
    intro h; have hh := congrArg Subtype.val h
    change 1 - bias.1 = 0 at hh; linarith [bias.2.2]
  change (((bernoulliMeasure true false u).prod
    ((geometricMeasure (unitInterval.symm u)).prod (geometricMeasure u))).map select).real {1} = _
  rw [map_measureReal_apply (measurable_of_countable select) (measurableSet_singleton _), event,
    measureReal_union disj (Set.to_countable b).measurableSet]
  simp [a, b, geometricMeasure_real_singleton hu, geometricMeasure_real_singleton hv,
    unitInterval.coe_symm_eq, u]
  ring

/-- The consensus limit: mix the strict exponential tails using an independent initial run. -/
noncomputable def consensusLimit (u : Set.Ioo (0 : ℝ) 1) : ProbabilityMeasure ℝ :=
  ((cutoffLaw u).prod holdingTimesLaw).map fun z => holdingTail z.1 z.2

open Filter
open scoped ENNReal NNReal Topology
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (wasserstein)

/-- A property of the realized matching holds with high probability if the mass of exceptions
tends to zero under the uniform stub bijection. Index `k` denotes graph size `k + 1`. -/
def Typical (d : (k : ℕ) → Degrees (k + 1)) (P : (k : ℕ) → (d k).Matching → Prop) : Prop :=
  Tendsto (fun k => (d k).matchingLaw.toOuterMeasure {w | ¬ P k w}) atTop (𝓝 0)

/-- Quenched convergence in `W₁`, in probability over graphs. A graph with positive
probability of never hitting has no real-valued absorption law; it counts as an exception,
not as a graph with distance zero. -/
def QuenchedLimit (d : (k : ℕ) → Degrees (k + 1))
    (L : (k : ℕ) → (d k).Matching → ProbabilityMeasure ℝ → Prop)
    (target : ProbabilityMeasure ℝ) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → Typical d fun k w =>
    ∃ μ : ProbabilityMeasure ℝ, L k w μ ∧ wasserstein 1 μ target < (ε : ℝ≥0∞)

end DirectedConfiguration
