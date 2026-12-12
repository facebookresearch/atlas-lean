/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.StationaryIncrements
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Stationary invasion rates on the faces of a stochastic community

The sign test distinguishes the two quantifiers in Definition 2.1: every outsider must have
negative growth, but the resident with positive growth may depend on the boundary mixture.
A separate one-species construction distinguishes exponential extinction from convergence
of the time-normalized logarithmic density along an individual trajectory.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Biology.PopulationDynamics

/-- On a finite list of species and an auxiliary state space `Y`, the relative interior of the
face indexed by `I` consists of the density vectors and auxiliary states at which precisely the
species in `I` have positive density. For `I = ∅` all densities vanish.

Sources: Hening, Nguyen and Chesson, J. Math. Biol. 82 (2021), §2.2, before Definition 2.1. -/
def communityInterior {n : ℕ} (Y : Type*) (I : Finset (Fin n)) :
    Set ((Fin n → ℝ≥0) × Y) := {z | ∀ i, 0 < z.1 i ↔ i ∈ I}

/-- The relative extinction boundary of a face `I` consists of states with all outsider densities
zero and at least one resident density zero. The boundary of the empty face is empty.

Sources: Hening, Nguyen and Chesson, J. Math. Biol. 82 (2021), §2.2, before Definition 2.1. -/
def communityBoundary {n : ℕ} (Y : Type*) (I : Finset (Fin n)) :
    Set ((Fin n → ℝ≥0) × Y) := {z | (∀ i ∉ I, z.1 i = 0) ∧ ∃ i ∈ I, z.1 i = 0}

/-- For a one-step Markov kernel `κ`, the ergodic boundary laws carried by `A` are the extreme
invariant probability measures giving mass one to the extinction set (some density zero) and
carried almost everywhere by `A`: its complement is null even if `A` is not measurable. This
does not require containment of the topological support.

Sources: Hening, Nguyen and Chesson, J. Math. Biol. 82 (2021), §§2.1–2.2, definitions of
`M`, `M^{I,+}` and `M^{I,∂}`. -/
def ergodicBoundaryLawsOn {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel ((Fin n → ℝ≥0) × Y) ((Fin n → ℝ≥0) × Y))
    (A : Set ((Fin n → ℝ≥0) × Y)) : Set (Measure ((Fin n → ℝ≥0) × Y)) :=
  {μ | μ ∈ ({ν | IsProbabilityMeasure ν ∧ κ.Invariant ν} : Set (Measure _)).extremePoints ℝ≥0 ∧
    μ {z | ∃ i, z.1 i = 0} = 1 ∧ ∀ᵐ z ∂μ, z ∈ A}

/-- For species-specific mean growth observables `g` on the community state, the invasion rate at
law `μ` is `∫ gᵢ dμ`. For discrete time `gᵢ` is the environmental mean log fitness; for a diffusion
it is the drift minus half the diagonal environmental variance times the squared noise coefficient.
This real integral takes Mathlib's default value zero outside its integrability domain.

Sources: Hening, Nguyen and Chesson, J. Math. Biol. 82 (2021), (2.3) and §3, p. 21. -/
noncomputable def invasionRate {ι Z : Type*} [MeasurableSpace Z] (g : ι → Z → ℝ)
    (μ : Measure Z) (i : ι) : ℝ := ∫ z, g i z ∂μ

/-- For a finite community with transition `κ` and integrable mean growth observables `g` at the
laws being tested, the finite-convex-hull test for `I` requires an ergodic extinction-set law on
its relative interior, negative growth of every outsider at every finite convex mixture of such
laws, and, unless `I` is empty, a positive growth rate of some member of `I` at each finite convex
mixture of ergodic laws on its relative boundary. The positive species may depend on the mixture.
This is a sign test on measures, not a pathwise extinction assertion. The definition itself
uses totalized real integrals and takes no integrability premise.

Sources: Hening, Nguyen and Chesson, J. Math. Biol. 82 (2021), Definition 2.1, (2.8)–(2.9),
with `Conv` here denoting the algebraic convex hull. -/
def passesFiniteMixtureTest {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel ((Fin n → ℝ≥0) × Y) ((Fin n → ℝ≥0) × Y))
    (g : Fin n → ((Fin n → ℝ≥0) × Y) → ℝ) (I : Finset (Fin n)) : Prop :=
  let A := ergodicBoundaryLawsOn κ (communityInterior Y I)
  let B := ergodicBoundaryLawsOn κ (communityBoundary Y I)
  A.Nonempty ∧ (∀ μ ∈ convexHull ℝ≥0 A, ∀ i ∉ I, invasionRate g μ i < 0) ∧
    (I.Nonempty → ∀ ν ∈ convexHull ℝ≥0 B, ∃ i ∈ I, 0 < invasionRate g ν i)

/-- For a finite community, testing every outsider for negative growth on all finite mixtures is
equivalent to testing it on each ergodic boundary law carried by `I`'s relative interior.
Nonemptiness of the interior-law family and the resident test on *every* relative-boundary
mixture are unchanged. No integrability premise is necessary: an outsider's strictly negative
integral cannot be the default zero assigned to a nonintegrable observable.

Sources: derived here from the finite-mixture form of Hening, Nguyen and Chesson,
J. Math. Biol. 82 (2021), Definition 2.1. -/
theorem passesFiniteMixtureTest_iff {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel ((Fin n → ℝ≥0) × Y) ((Fin n → ℝ≥0) × Y))
    (g : Fin n → ((Fin n → ℝ≥0) × Y) → ℝ) (I : Finset (Fin n)) :
    passesFiniteMixtureTest κ g I ↔
      (ergodicBoundaryLawsOn κ (communityInterior Y I)).Nonempty ∧
      (∀ μ ∈ ergodicBoundaryLawsOn κ (communityInterior Y I), ∀ i ∉ I, invasionRate g μ i < 0) ∧
      (I.Nonempty → ∀ ν ∈ convexHull ℝ≥0 (ergodicBoundaryLawsOn κ (communityBoundary Y I)),
        ∃ i ∈ I, 0 < invasionRate g ν i) := by
  constructor
  · rintro ⟨ha, hn, hp⟩
    exact ⟨ha, fun μ hm => hn μ (subset_convexHull _ _ hm), hp⟩
  · rintro ⟨ha, hn, hp⟩
    refine ⟨ha, fun μ hm i hi => ?_, hp⟩
    exact (integrable_integral_neg_of_mem_convexHull
      (fun ν hν => by
        have hneg : (∫ z, g i z ∂ν) < 0 := hn ν hν i hi
        exact ⟨Integrable.of_integral_ne_zero hneg.ne, hneg⟩) hm).2

/-- Consider a one-step update `T` drawing an independent environment with probability law `Q`
from a state with stationary probability law `μ`: the measurable update sends `μ × Q` to `μ`.
If a measurable real density `x` is positive `μ`-almost everywhere, its update is `x` times a
strictly positive fitness `F` almost everywhere, and `log F` is jointly integrable, then its
discrete invasion rate (the state average of mean log fitness) vanishes. No moment assumption on
`log x` or ergodicity assumption is required for this identity.

Sources: Hening, Nguyen and Chesson, J. Math. Biol. 82 (2021), Proposition 2.1; the identity
under joint integrability for a general stationary update is derived here. -/
theorem meanLogFitness_eq_zero_of_stationary {Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ]
    {μ : Measure Z} [IsProbabilityMeasure μ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {T : Z × Ξ → Z} (hT : MeasurePreserving T (μ.prod Q) μ)
    {x : Z → ℝ} (hx : Measurable x) (hr : ∀ᵐ z ∂μ, 0 < x z)
    {F : Z × Ξ → ℝ} (hf : ∀ᵐ p ∂μ.prod Q, 0 < F p)
    (hstep : ∀ᵐ p ∂μ.prod Q, x (T p) = x p.1 * F p)
    (hint : Integrable (fun p => Real.log (F p)) (μ.prod Q)) :
    (∫ z, ∫ ξ, Real.log (F (z, ξ)) ∂Q ∂μ) = 0 := by
  have hfst : MeasurePreserving Prod.fst (μ.prod Q) μ := measurePreserving_fst
  have h := (hT.hasLaw.identDistrib hfst.hasLaw).comp (Real.measurable_log.comp hx)
  have heq : (fun p => Real.log (x (T p)) - Real.log (x p.1)) =ᵐ[μ.prod Q]
      fun p => Real.log (F p) := by
    filter_upwards [hfst.quasiMeasurePreserving.tendsto_ae hr, hf, hstep] with p hp hF hs
    rw [hs, Real.log_mul hp.ne' hF.ne', add_sub_cancel_left]
  rw [← integral_prod _ hint, ← integral_congr_ae heq]
  exact h.integral_sub_eq_zero (hint.congr heq.symm)

/-- For species `i` with integrable per-capita drift `fᵢ` and integrable squared noise coefficient
`gᵢ²` at `μ`, the integral of the Itô-corrected growth observable is the mean drift minus half
`σᵢᵢ` times the mean squared noise. For the algebraic identity `μ` need not be stationary or a
probability, and the real matrix `σ` need not be a covariance matrix.

Sources: Hening, Nguyen and Chesson, J. Math. Biol. 82 (2021), §3, p. 21, the invasion rate before
Proposition 3.1; the separated expectation formula follows by linearity. -/
theorem diffusionInvasionRate_eq {ι Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (f g : ι → Z → ℝ) (σ : ι → ι → ℝ) (i : ι)
    (hf : Integrable (f i) μ) (hg : Integrable (fun z => g i z ^ 2) μ) :
    invasionRate (fun j z => f j z - σ j j * g j z ^ 2 / 2) μ i =
      (∫ z, f i z ∂μ) - σ i i * (∫ z, g i z ^ 2 ∂μ) / 2 := by
  unfold invasionRate
  rw [integral_sub hf ((hg.const_mul _).div_const _), integral_div, integral_const_mul]

/-- The invasion rate of a finite nonnegative mixture is the corresponding weighted sum of the
component invasion rates, provided the chosen species' growth is integrable at each component.
In particular this applies to simplex weights (sum one); normalization is not needed for linearity.

Sources: derived here from (2.3) in Hening, Nguyen and Chesson, J. Math. Biol. 82 (2021). -/
theorem invasionRate_weightedSum {ι Z J : Type*} [MeasurableSpace Z] [Fintype J]
    (g : ι → Z → ℝ) (μ : J → Measure Z) (w : J → ℝ≥0) (i : ι)
    (hint : ∀ j, Integrable (g i) (μ j)) :
    invasionRate g (∑ j, w j • μ j) i = ∑ j, (w j : ℝ) * invasionRate g (μ j) i := by
  unfold invasionRate
  rw [integral_finsetSum_measure (fun j _ => (hint j).smul_measure_nnreal (c := w j))]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

end Biology.PopulationDynamics

/-! ## A one-species trajectory with no limiting logarithmic rate -/

open Filter Topology

namespace Biology.PopulationDynamics.OscillatingFitness

private def digit (n : ℕ) : Fin 3 := if Nat.log 2 n % 2 = 0 then 0 else 2

private noncomputable def code (n : ℕ) := Real.ofDigits fun j => digit (n + j)

private def clip (v : ℝ) : ℝ := max 0 (min v 1)

private lemma clip_eq {v : ℝ} (h₀ : 0 ≤ v) (h₁ : v ≤ 1) : clip v = v := by
  simp [clip, min_eq_left h₁, max_eq_right h₀]

private lemma clip_bounds (v : ℝ) : 0 ≤ clip v ∧ clip v ≤ 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_right ..)⟩

private def digitValue (y : ℝ) := clip (3 * y - 1)

private def shift (y : ℝ) := clip (3 * y - 2 * digitValue y)

private noncomputable def fitness (y : ℝ) := (1 / 4 : ℝ) - (3 / 16) * digitValue y

private lemma code_step (n : ℕ) :
    3 * code n = ((digit n : ℕ) : ℝ) + code (n + 1) := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun j => digit (n + j)) 1
  have he : code n = (digit n : ℝ) * (3 : ℝ)⁻¹ + (3 : ℝ)⁻¹ * code (n + 1) := by
    simpa [code, Real.ofDigitsTerm, add_assoc, add_left_comm, add_comm] using h
  linarith

private lemma code_decode (n : ℕ) :
    digitValue (code n) = (if Nat.log 2 n % 2 = 0 then 0 else 1) ∧
    shift (code n) = code (n + 1) := by
  have h := code_step n
  have h₀ : 0 ≤ code (n + 1) := Real.ofDigits_nonneg _
  have h₁ : code (n + 1) ≤ 1 := Real.ofDigits_le_one _
  by_cases hb : Nat.log 2 n % 2 = 0
  · have h : 3 * code n = code (n + 1) := by simpa [digit, hb] using h
    have hc : digitValue (code n) = 0 := by
      simp [digitValue, clip, max_eq_left (show min (3 * code n - 1) 1 ≤ 0 from
        (min_le_left ..).trans (by linarith))]
    simp [hb, hc, shift, h, clip_eq h₀ h₁]
  · have h : 3 * code n = 2 + code (n + 1) := by simpa [digit, hb] using h
    have hc : digitValue (code n) = 1 := by
      simp [digitValue, clip, min_eq_right (show 1 ≤ 3 * code n - 1 by linarith)]
    simp [hb, hc, shift, show 3 * code n - 2 = code (n + 1) by linarith, clip_eq h₀ h₁]

private noncomputable def logPop (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => logPop a n + Real.log (fitness (code n))

private noncomputable def blockRate (k : ℕ) : ℝ :=
  if k % 2 = 0 then Real.log (1 / 4) else Real.log (1 / 16)

private lemma block (a : ℝ) (k m : ℕ) (hm : m ≤ 2 ^ k) :
    logPop a (2 ^ k + m) = logPop a (2 ^ k) + m * blockRate k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlog : Nat.log 2 (2 ^ k + m) = k :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    have hd := (code_decode (2 ^ k + m)).1
    rw [hlog] at hd
    have hfit : Real.log (fitness (code (2 ^ k + m))) = blockRate k := by
      unfold fitness blockRate
      rw [hd]
      split <;> norm_num
    rw [show 2 ^ k + (m + 1) = (2 ^ k + m) + 1 by omega, logPop, ih (by omega), hfit]
    push_cast
    ring

private lemma no_rate (a l : ℝ) : ¬ Tendsto (fun n : ℕ => logPop a n / n) atTop (𝓝 l) := by
  intro h
  let A (k : ℕ) := logPop a (2 ^ k) / ((2 : ℝ) ^ k)
  have hN : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hA : Tendsto A atTop (𝓝 l) := by simpa [A, Function.comp_def] using h.comp hN
  have hdiff (k : ℕ) : 2 * A (k + 1) - A k = blockRate k := by
    have hb := block a k (2 ^ k) le_rfl
    have hp : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    simp only [A, hp, hb, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    field_simp
    ring
  have hd : Tendsto blockRate atTop (𝓝 l) := by
    have ht := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hA.comp (tendsto_add_atTop_nat 1))).sub hA
    simpa only [Function.comp_def, hdiff, show 2 * l - l = l by ring] using ht
  have hev : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun k hk => by omega
  have hod : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun k hk => by omega
  have hl (q : ℝ) (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) (hq : ∀ k, blockRate (s k) = q) :
      q = l := by
    have ht : Tendsto (fun _ : ℕ => q) atTop (𝓝 l) := by
      simpa [Function.comp_def, hq] using hd.comp hs
    exact tendsto_nhds_unique tendsto_const_nhds ht
  have h₀ := hl (Real.log (1 / 4)) _ hev (fun k => by simp [blockRate])
  have h₁ := hl (Real.log (1 / 16)) _ hod (fun k => by simp [blockRate, Nat.add_mod])
  exact (Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (1 / 16 : ℝ) < 1 / 4)).ne
    (h₁.trans h₀.symm)

private lemma drift_bounds {x y f v : ℝ} (hx : 0 ≤ x) (hf : 1 / 16 ≤ f ∧ f ≤ 1 / 4)
    (hv : 0 ≤ v ∧ v ≤ 1) :
    (1 + x * f + |v|) / Real.sqrt f ≤ (1 + x + |y|) / 2 + 8 ∧
    1 + x * f + |v| ≤ (1 + x + |y|) / 2 + 2 := by
  rw [abs_of_nonneg hv.1]
  have hs := Real.sq_sqrt (show 0 ≤ f by linarith [hf.1])
  have hl : 1 / 4 ≤ Real.sqrt f := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1 / 4 + Real.sqrt f by positivity), hf.1]
  have hu : Real.sqrt f ≤ 1 / 2 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt f + 1 / 2 by positivity), hf.2]
  have hp : 0 < Real.sqrt f := by linarith
  constructor
  · calc
      (1 + x * f + v) / Real.sqrt f = (1 + v) / Real.sqrt f + x * Real.sqrt f := by
        apply (div_eq_iff hp.ne').2
        rw [add_mul, div_mul_cancel₀ _ hp.ne']
        nlinarith [congrArg (x * ·) hs]
      _ ≤ 8 + x * (1 / 2) := add_le_add ((div_le_iff₀ hp).2 (by linarith [hv.2]))
        (mul_le_mul_of_nonneg_left hu hx)
      _ ≤ _ := by linarith [abs_nonneg y]
  · linarith [mul_le_mul_of_nonneg_left hf.2 hx, hv.2, abs_nonneg y]

/-- A continuous auxiliary update `G : ℝ → ℝ` fixing zero and valued in `[0,1]`, a continuous
fitness `F` valued in `[1/16,1/4]`, and an orbit `y` of `G` can satisfy both deterministic drift
bounds `V(next)/√F ≤ V/2 + 8` and `V(next) ≤ V/2 + 2` for `V(x,v)=1+x+|v|` at all `x ≥ 0`, yet
for every positive initial density there is a positive trajectory `X` following the update
`Xₙ₊₁ = Xₙ F(yₙ)` for which `log Xₙ / n` has no real limit.

Sources: constructed here to test the ordinary-limit event of Hening, Nguyen and Chesson,
J. Math. Biol. 82 (2021), Theorems 2.5–2.6. -/
theorem exists_contracting_fitness_without_logRate : ∃ (G F : ℝ → ℝ) (y : ℕ → ℝ),
    Continuous G ∧ Continuous F ∧ G 0 = 0 ∧
    (∀ v, 0 ≤ G v ∧ G v ≤ 1) ∧ (∀ v, 1 / 16 ≤ F v ∧ F v ≤ 1 / 4) ∧
    (∀ x : ℝ, 0 ≤ x → ∀ v : ℝ,
      (1 + x * F v + |G v|) / Real.sqrt (F v) ≤ (1 + x + |v|) / 2 + 8 ∧
      1 + x * F v + |G v| ≤ (1 + x + |v|) / 2 + 2) ∧
    (∀ n, y (n + 1) = G (y n)) ∧ ∀ x₀ : ℝ, 0 < x₀ → ∃ X : ℕ → ℝ,
      X 0 = x₀ ∧ (∀ n, 0 < X n) ∧ (∀ n, X (n + 1) = X n * F (y n)) ∧
      ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => Real.log (X n) / n) atTop (𝓝 l) := by
  have hf (v : ℝ) : 1 / 16 ≤ fitness v ∧ fitness v ≤ 1 / 4 := by
    have hb := clip_bounds (3 * v - 1)
    unfold fitness digitValue
    constructor <;> linarith [hb.1, hb.2]
  refine ⟨shift, fitness, code, ?_, ?_, by norm_num [shift, digitValue, clip],
    fun _ => clip_bounds _, hf, fun x hx v => drift_bounds hx (hf v) (clip_bounds _),
    fun n => (code_decode n).2.symm, ?_⟩
  · unfold shift digitValue clip
    fun_prop
  · unfold fitness digitValue clip
    fun_prop
  · intro x₀ hx
    refine ⟨fun n => Real.exp (logPop (Real.log x₀) n), Real.exp_log hx,
      fun n => Real.exp_pos _, ?_, ?_⟩
    · intro n
      have hpos : 0 < fitness (code n) := by
        have hb := (clip_bounds (3 * code n - 1)).2
        unfold fitness digitValue
        linarith
      simp only [logPop, Real.exp_add, Real.exp_log hpos]
    · rintro ⟨l, hl⟩
      exact no_rate _ l (by simpa using hl)

end Biology.PopulationDynamics.OscillatingFitness
