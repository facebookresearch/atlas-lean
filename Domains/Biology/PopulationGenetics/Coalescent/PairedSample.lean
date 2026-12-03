/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.VariableSFS
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Two copies from each of two populations

At one polarized site record the two counts of derived copies. A daughter pair either
reaches the split separately or coalesces before reaching the split. The two survival decisions
are independent (isolated branches). The ancestral sample is exchangeable: when only one
lineage arrives from a daughter, retain the first of its two ancestral slots and give that
slot's state to both tips. The unused slot is an auxiliary sample, not another daughter edge.
Thus a uniformly placed ancestral mark can be restricted from four slots even when only two
or three reach the split. The daughter contribution counts marks below the split instead.

All lengths are in generations. The seven entries of `holdingForm` are *coefficients*
per unit mutation rate, not finite-rate probabilities. Ancestral holding times need not be
those of a constant-size population. At finite rates `Experiment.observedPMF` gives a joint
law: zero hits go to the residual, one hit is classified by its descendant copies, and only
multiple hits are scored by a chosen kernel. `Experiment.observed_firstOrder` proves all seven
slopes without specifying a finite-rate multiple-hit convention.

Source: P. Sjödin, J. McKenna and M. Jakobsson, “Estimating divergence times from DNA
sequences”, *Genetics* 217 (2021), iyab008, Theory, Table 2, equations (1)–(2), and Appendix,
<https://doi.org/10.1093/genetics/iyab008>.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.PairedSample

open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS

/-- The seven segregating count pairs. The two remaining cells are monomorphic. -/
inductive Pattern where
  | p10 | p01 | p20 | p02 | p11 | p21 | p12
  deriving DecidableEq

instance : Fintype Pattern where
  elems := {.p10, .p01, .p20, .p02, .p11, .p21, .p12}
  complete p := by cases p <;> decide

/-- Observed derived-copy counts, in population order. -/
def Pattern.counts : Pattern → ℕ × ℕ
  | .p10 => (1, 0) | .p01 => (0, 1) | .p20 => (2, 0) | .p02 => (0, 2)
  | .p11 => (1, 1) | .p21 => (2, 1) | .p12 => (1, 2)

/-- Exchange the two observed populations. -/
def Pattern.swap : Pattern → Pattern
  | .p10 => .p01 | .p01 => .p10 | .p20 => .p02 | .p02 => .p20
  | .p11 => .p11 | .p21 => .p12 | .p12 => .p21

/-- Number of ways to mark `a` of a daughter's two ancestral slots and see `i` marked tips.
If the pair has coalesced, both tips inherit slot one, and only slot two is free. -/
def slotWays (survives : Bool) (i a : ℕ) : ℕ :=
  if survives then if i = a then Nat.choose 2 a else 0
  else if i = 0 then Nat.choose 1 a else if i = 2 ∧ 0 < a then Nat.choose 1 (a - 1) else 0

/-- Restrict an exchangeable four-slot sample with `r` marked slots to the arriving lineages.
For `r ≤ 4` the numerator counts subsets giving `(i,j)` and the denominator counts all
size-`r` subsets. For `r > 4`, division by zero gives zero, not a conditional law. -/
noncomputable def restriction (u v : Bool) (i j r : ℕ) : ℝ :=
  (∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
    if a + b = r then slotWays u i a * slotWays v j b else 0 : ℕ) / (Nat.choose 4 r : ℝ)

/-- Length of daughter edges whose single mark is observed `i` times: two external edges
until coalescence, then one shared edge, or two external edges throughout. -/
def daughter (u : Bool) (t n : ℝ) (i : ℕ) : ℝ :=
  if i = 1 then 2 * (if u then t else n) else if i = 2 ∧ !u then t - n else 0

/-- Table 2 as a sampling map, conditional on the two survival decisions. `b r` is the
ancestral length subtending `r` of four exchangeable slots. -/
noncomputable def conditional (u v : Bool) (t s n m : ℝ) (b : ℕ → ℝ) (p : Pattern) : ℝ :=
  let (i, j) := p.counts
  (if j = 0 then daughter u t n i else 0) + (if i = 0 then daughter v s m j else 0) +
    restriction u v i j 1 * b 1 + restriction u v i j 2 * b 2 + restriction u v i j 3 * b 3

/-- Average a conditional quantity over the four outcomes of two independent daughter choices.
`a` and `b` are the probabilities of *survival without coalescence*, not of coalescence. -/
def mix (a b : ℝ) (f : Bool → Bool → ℝ) : ℝ :=
  (1 - a) * (1 - b) * f false false + (1 - a) * b * f false true +
    a * (1 - b) * f true false + a * b * f true true

/-- Equation (1), per unit rate, with a general exchangeable ancestral spectrum. -/
noncomputable def spectrumForm (a b t s n m x y z : ℝ) : Pattern → ℝ
  | .p10 => 2 * (1 - a) * n + 2 * a * (t + x / 4) + a * (1 - b) * y / 3
  | .p01 => 2 * (1 - b) * m + 2 * b * (s + x / 4) + (1 - a) * b * y / 3
  | .p20 => (1 - a) * (t + x / 4 - n) + (2 - a - b + a * b) * y / 6 + (1 - b) * z / 4
  | .p02 => (1 - b) * (s + x / 4 - m) + (2 - a - b + a * b) * y / 6 + (1 - a) * z / 4
  | .p11 => 2 * a * b * y / 3
  | .p21 => (1 - a) * b * y / 3 + b * z / 2
  | .p12 => a * (1 - b) * y / 3 + a * z / 2

/-- Averaging single-mark counts gives equation (1) in all seven cells. -/
theorem mix_conditional (a b t s n m : ℝ) (B : ℕ → ℝ) (p : Pattern) :
    mix a b (fun u v => conditional u v t s n m B p) =
      spectrumForm a b t s n m (B 1) (B 2) (B 3) p := by
  cases p <;> norm_num [mix, conditional, Pattern.counts, daughter, restriction, slotWays,
    Finset.sum_range_succ, Nat.choose, spectrumForm] <;> ring

/-- Equation (2) per unit mutation rate: `h k` is the mean time with `k` ancestral lineages
in a sample started with four. The paper's scaled parameters are `τ k = μ * h k`. -/
noncomputable def holdingForm (a b t s n m : ℝ) (h : ℕ → ℝ) : Pattern → ℝ
  | .p10 => 2 * (1 - a) * n + 2 * a * (t + h 4) +
      a * (4 - b) * (2 * h 2 + 3 * h 3) / 9 - a * h 2 / 3
  | .p01 => 2 * (1 - b) * m + 2 * b * (s + h 4) +
      (4 - a) * b * (2 * h 2 + 3 * h 3) / 9 - b * h 2 / 3
  | .p20 => (1 - a) * (t + h 4 - n) +
      (5 - 4 * a - b + a * b) * (2 * h 2 + 3 * h 3) / 18 + (a - b) * h 2 / 6
  | .p02 => (1 - b) * (s + h 4 - m) +
      (5 - a - 4 * b + a * b) * (2 * h 2 + 3 * h 3) / 18 + (b - a) * h 2 / 6
  | .p11 => 2 * a * b * (2 * h 2 + 3 * h 3) / 9
  | .p21 => b * (1 - a) * (2 * h 2 + 3 * h 3) / 9 + b * h 2 / 3
  | .p12 => a * (1 - b) * (2 * h 2 + 3 * h 3) / 9 + a * h 2 / 3

/-- Conditional on the four-sample holding times, the per-rate ancestral spectrum averages
actual block counts over the successive uniform pair joins. The expectation is taken over the
random-joining topology independently of the holding times. -/
theorem ancestral_randomJoining (h : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) (hi' : i < 4) :
    variableSFS 2 4 h i = ∑ k ∈ Finset.Icc 2 4,
      (MathlibExt.Biology.PopulationGenetics.Coalescent.SiteFrequencySpectrum.joinStep^[4 - k]
        (fun blocks => (blocks.count i : ℝ))) (List.replicate 4 1) * h k := by
  simp only [variableSFS, div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [MathlibExt.Biology.PopulationGenetics.Coalescent.SiteFrequencySpectrum.joinStep_iterate_count
    (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hi hi']
  rfl

/-- The singletons, doubletons and tripletons of the panmictic ancestral four-sample,
from the variable-size random-joining spectrum, not constant-size holding times. -/
theorem four_spectrum (h : ℕ → ℝ) :
    variableSFS 2 4 h 1 = 2 * h 2 / 3 + 2 * h 3 + 4 * h 4 ∧
    variableSFS 2 4 h 2 = 2 * h 2 / 3 + h 3 ∧ variableSFS 2 4 h 3 = 2 * h 2 / 3 := by
  have hr : Finset.Icc 2 4 = ({2, 3, 4} : Finset ℕ) := by decide
  norm_num [variableSFS, sfsKernel, hr, Nat.choose]
  constructor <;> ring

/-- The exchangeable restriction and the daughter mixture give the holding-time form. -/
theorem mix_holding (a b t s n m : ℝ) (h : ℕ → ℝ) (p : Pattern) :
    mix a b (fun u v => conditional u v t s n m (variableSFS 2 4 h) p) =
      holdingForm a b t s n m h p := by
  rw [mix_conditional, (four_spectrum h).1, (four_spectrum h).2.1, (four_spectrum h).2.2]
  cases p <;> simp only [spectrumForm, holdingForm] <;> ring

/-- Exchanging the daughter labels transposes the observed cell. -/
theorem holding_swap (a b t s n m : ℝ) (h : ℕ → ℝ) (p : Pattern) :
    holdingForm a b t s n m h p.swap = holdingForm b a s t m n h p := by
  cases p <;> simp only [Pattern.swap, holdingForm] <;> ring

/-- A contrast of the seven first-order coefficients identifies the difference in times.
Multiplication by the common rate gives the difference on the mutation scale. -/
theorem time_difference (a b t s n m : ℝ) (h : ℕ → ℝ) :
    let c := holdingForm a b t s n m h
    t - s = (c .p10 - c .p01) / 2 + (c .p20 - c .p02) + (c .p21 - c .p12) / 2 := by
  dsimp [holdingForm]
  ring

/-- A common shift of both split times is invisible if offset by the opposite shift of
`E[T₄₄]`. This is an invariance of the first-order observation map on summary parameters;
it asserts neither invariance at finite rates nor realizability by every demographic family. -/
theorem holding_shift (a b t s n m δ : ℝ) (h : ℕ → ℝ) :
    holdingForm a b (t + δ) (s + δ) n m (Function.update h 4 (h 4 - δ)) =
      holdingForm a b t s n m h := by
  funext p
  cases p <;> norm_num [holdingForm, Function.update]

open MeasureTheory Filter
open scoped Topology

/-- One daughter branch in generations. `age` is sampled from the coalescence-time law
*given coalescence before the split*; it is unused when the pair survives, including when
survival has probability one. The endpoints allow instantaneous events as limits. -/
structure Daughter (Ω : Type*) where
  survival : Set.Icc (0 : ℝ) 1
  time : ℝ
  age : Ω → ℝ
  age_mem : ∀ ω, age ω ∈ Set.Icc 0 time

/-- The four-slot ancestral genealogy can be averaged over labels and random joining before
integrating the times: the total Poisson exposure depends on epoch durations, not topology.
`T k` is only read at `k = 2, 3, 4`. A common latent draw may couple the durations; the two
survival flags are drawn independently of it with `mix`. No size or panmixia assumption on
an individual daughter is needed. -/
structure Experiment (Ω : Type*) where
  left : Daughter Ω
  right : Daughter Ω
  T : ℕ → Ω → ℝ
  T_nonneg : ∀ k ∈ Finset.Icc 2 4, ∀ ω, 0 ≤ T k ω

/-- A surviving pair contributes two copies for the whole duration. A pair coalescing at `n`
contributes two up to `n` and one from `n` to the split at `t`. -/
def exposure (u : Bool) (t n : ℝ) : ℝ := if u then 2 * t else t + n

/-- Total marked-edge exposure on the augmented tree (including the unused ancestral slots).
Marks carried only by unused slots can never segregate in the observed sample. -/
def Experiment.total {Ω : Type*} (e : Experiment Ω) (u v : Bool) (ω : Ω) : ℝ :=
  exposure u e.left.time (e.left.age ω) + exposure v e.right.time (e.right.age ω) +
    2 * e.T 2 ω + 3 * e.T 3 ω + 4 * e.T 4 ω

/-- Expected length inducing a given cell conditional on the durations and survival flags.
The topology average uses the random-joining spectrum with unit rate (`θ = 2`), followed by
uniform ancestral label assignment through `restriction`. -/
noncomputable def Experiment.cell {Ω : Type*} (e : Experiment Ω) (u v : Bool) (p : Pattern)
    (ω : Ω) : ℝ := conditional u v e.left.time e.right.time (e.left.age ω) (e.right.age ω)
      (variableSFS 2 4 (fun k => e.T k ω)) p

/-- Nonnegative exposure on every conditional genealogy. -/
theorem Experiment.total_nonneg {Ω : Type*} (e : Experiment Ω) (u v : Bool) (ω : Ω) :
    0 ≤ e.total u v ω := by
  have l := e.left.age_mem ω
  have r := e.right.age_mem ω
  have l' := l.1.trans l.2
  have r' := r.1.trans r.2
  have l₀ := l.1
  have r₀ := r.1
  have h₂ := e.T_nonneg 2 (by decide) ω
  have h₃ := e.T_nonneg 3 (by decide) ω
  have h₄ := e.T_nonneg 4 (by decide) ω
  cases u <;> cases v <;> dsimp [Experiment.total, exposure] <;> positivity

/-- Exact probability of precisely one mark of the requested class and no other mark, averaged
across genealogies. Given total exposed length `L` and class length `c`, independent Poisson
marks give `μ*c*exp(-μ*L)`. Zero and multiple marks are outside this event. -/
noncomputable def oneMark {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (L c : Ω → ℝ) (μ : ℝ) : ℝ := ∫ ω, μ * (c ω * Real.exp (-(μ * L ω))) ∂P

/-- The first-order coefficient is the expected class length, even for unbounded genealogies.
Only a finite first moment of the class length is needed for the one-sided limit. -/
theorem oneMark_slope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {L c : Ω → ℝ}
    (hL : Measurable L) (hn : ∀ᵐ ω ∂P, 0 ≤ L ω) (hc : Integrable c P) :
    Tendsto (fun μ => oneMark P L c μ / μ) (𝓝[>] 0) (𝓝 (∫ ω, c ω ∂P)) := by
  have he (μ : ℝ) : Measurable (fun ω => Real.exp (-(μ * L ω))) := by fun_prop
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := 𝓝[>] (0 : ℝ))
    (F := fun μ ω => c ω * Real.exp (-(μ * L ω))) (fun ω => ‖c ω‖)
    (.of_forall fun μ => hc.aestronglyMeasurable.mul (he μ).aestronglyMeasurable) (by
      filter_upwards [self_mem_nhdsWithin] with μ hμ
      filter_upwards [hn] with ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by
        exact neg_nonpos.mpr (mul_nonneg (le_of_lt hμ) hω)))) hc.norm (by
      apply ae_of_all
      intro ω
      have h : Continuous (fun μ : ℝ => c ω * Real.exp (-(μ * L ω))) := by fun_prop
      simpa using h.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  rw [oneMark, integral_const_mul, mul_div_cancel_left₀ _ (ne_of_gt hμ)]

/-- The finite mixture of one-mark event probabilities; all polynomial identities below
apply to its slope, not its value at a positive rate. -/
noncomputable def Experiment.single {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (P : Measure Ω) (p : Pattern) (μ : ℝ) : ℝ :=
  mix e.left.survival e.right.survival fun u v => oneMark P (e.total u v) (e.cell u v p) μ

private theorem mix_tendsto {f : Bool → Bool → ℝ → ℝ} {g : Bool → Bool → ℝ} (a b : ℝ)
    (h : ∀ u v, Tendsto (f u v) (𝓝[>] 0) (𝓝 (g u v))) :
    Tendsto (fun μ => mix a b (fun u v => f u v μ)) (𝓝[>] 0) (𝓝 (mix a b g)) := by
  exact ((((tendsto_const_nhds.mul (h false false)).add
    (tendsto_const_nhds.mul (h false true))).add (tendsto_const_nhds.mul (h true false))).add
    (tendsto_const_nhds.mul (h true true)))

/-- Conditional cell lengths have finite means whenever the five duration inputs do. -/
theorem Experiment.integrable_cell {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (e : Experiment Ω) (hl : Integrable e.left.age P)
    (hr : Integrable e.right.age P)
    (ht : ∀ k ∈ Finset.Icc 2 4, Integrable (e.T k) P) (u v : Bool) (p : Pattern) :
    Integrable (e.cell u v p) P := by
  have h₂ := ht 2 (by decide)
  have h₃ := ht 3 (by decide)
  have h₄ := ht 4 (by decide)
  unfold cell conditional
  simp only [(four_spectrum _).1, (four_spectrum _).2.1, (four_spectrum _).2.2]
  cases p <;> cases u <;> cases v <;> dsimp [Pattern.counts, daughter] <;> fun_prop

/-- Taking expectations commutes with the two daughter choices and the ancestral projection.
No independence between successive ancestral holding times is used. -/
theorem Experiment.mean_cell {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (e : Experiment Ω) (hl : Integrable e.left.age P)
    (hr : Integrable e.right.age P)
    (ht : ∀ k ∈ Finset.Icc 2 4, Integrable (e.T k) P) (p : Pattern) :
    mix e.left.survival e.right.survival (fun u v => ∫ ω, e.cell u v p ω ∂P) =
      holdingForm e.left.survival e.right.survival e.left.time e.right.time
        (∫ ω, e.left.age ω ∂P) (∫ ω, e.right.age ω ∂P) (fun k => ∫ ω, e.T k ω ∂P) p := by
  rw [← mix_holding]
  congr 1
  funext u v
  have h₂ := ht 2 (by decide)
  have h₃ := ht 3 (by decide)
  have h₄ := ht 4 (by decide)
  unfold cell conditional
  simp only [(four_spectrum _).1, (four_spectrum _).2.1, (four_spectrum _).2.2]
  cases p <;> cases u <;> cases v <;> dsimp [Pattern.counts, daughter] <;>
    simp (disch := fun_prop) only [integral_add, integral_sub, integral_const_mul, integral_div,
      integral_const, probReal_univ, one_smul]

/-- For every segregating pattern, its single-hit probability divided by the mutation rate
tends to the corresponding entry of equation (2) from the right. Generations are unscaled. -/
theorem Experiment.single_slope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (e : Experiment Ω) (hl : Integrable e.left.age P)
    (hr : Integrable e.right.age P)
    (ht : ∀ k ∈ Finset.Icc 2 4, Integrable (e.T k) P)
    (hT : ∀ k ∈ Finset.Icc 2 4, Measurable (e.T k))
    (ml : Measurable e.left.age) (mr : Measurable e.right.age)
    (p : Pattern) : Tendsto (fun μ => e.single P p μ / μ) (𝓝[>] 0)
      (𝓝 (holdingForm e.left.survival e.right.survival e.left.time e.right.time
        (∫ ω, e.left.age ω ∂P) (∫ ω, e.right.age ω ∂P) (fun k => ∫ ω, e.T k ω ∂P) p)) := by
  have hm₂ := hT 2 (by decide)
  have hm₃ := hT 3 (by decide)
  have hm₄ := hT 4 (by decide)
  rw [← e.mean_cell P hl hr ht]
  have h (u v : Bool) := oneMark_slope P (L := e.total u v) (c := e.cell u v p)
    (by cases u <;> cases v <;> unfold Experiment.total <;> simp only [exposure] <;> fun_prop)
    (ae_of_all _ (e.total_nonneg u v)) (e.integrable_cell P hl hr ht u v p)
  apply (mix_tendsto _ _ h).congr'
  exact .of_forall fun μ => by simp [single, mix, add_div, mul_div_assoc]

/-- The seven single-mark cells and their complement. The complement includes outcomes
which are monomorphic after subsampling and all multiple hits; it is not an assignment
of a recurrent change to a polarized state. -/
noncomputable def Experiment.law {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (P : Measure Ω) (μ : ℝ) : Option Pattern → ℝ
  | some p => e.single P p μ
  | none => 1 - ∑ p, e.single P p μ

/-- Normalization of the finite outcome law. -/
theorem Experiment.sum_law {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (P : Measure Ω) (μ : ℝ) : ∑ p, e.law P μ p = 1 := by
  rw [Fintype.sum_option]
  simp [law]

private theorem restrict_nonneg (u v : Bool) (i j r : ℕ) : 0 ≤ restriction u v i j r := by
  unfold restriction
  positivity

private theorem daughter_nonneg (u : Bool) {t n : ℝ} (hn : n ∈ Set.Icc 0 t) (i : ℕ) :
    0 ≤ daughter u t n i := by
  have h := hn.1.trans hn.2
  have h' := hn.1
  unfold daughter
  split
  · cases u <;> dsimp <;> positivity
  · split
    · exact sub_nonneg.mpr hn.2
    · rfl

/-- Every conditional segregating class has nonnegative expected branch length. -/
theorem Experiment.cell_nonneg {Ω : Type*} (e : Experiment Ω) (u v : Bool) (p : Pattern) (ω : Ω) :
    0 ≤ e.cell u v p ω := by
  have h₂ := e.T_nonneg 2 (by decide) ω
  have h₃ := e.T_nonneg 3 (by decide) ω
  have h₄ := e.T_nonneg 4 (by decide) ω
  have hd₁ := daughter_nonneg u (e.left.age_mem ω) p.counts.1
  have hd₂ := daughter_nonneg v (e.right.age_mem ω) p.counts.2
  have h₁' := restrict_nonneg u v p.counts.1 p.counts.2 1
  have h₂' := restrict_nonneg u v p.counts.1 p.counts.2 2
  have h₃' := restrict_nonneg u v p.counts.1 p.counts.2 3
  unfold cell conditional
  simp only [(four_spectrum _).1, (four_spectrum _).2.1, (four_spectrum _).2.2]
  split_ifs <;> positivity

/-- Subsampling can discard marks, but the seven class lengths never exceed the total
exposure. The unused slots may contribute to either monomorphic cell. -/
theorem Experiment.sum_cell_le {Ω : Type*} (e : Experiment Ω) (u v : Bool) (ω : Ω) :
    ∑ p, e.cell u v p ω ≤ e.total u v ω := by
  have h₂ := e.T_nonneg 2 (by decide) ω
  have h₃ := e.T_nonneg 3 (by decide) ω
  have h₄ := e.T_nonneg 4 (by decide) ω
  have hu : (Finset.univ : Finset Pattern) =
      {.p10, .p01, .p20, .p02, .p11, .p21, .p12} := rfl
  rw [hu]
  cases u <;> cases v <;>
    norm_num [cell, conditional, Pattern.counts, restriction, slotWays, Nat.choose,
      Finset.sum_range_succ, daughter, total, exposure, (four_spectrum _).1,
      (four_spectrum _).2.1, (four_spectrum _).2.2] <;> linarith

private theorem mix_nonneg {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    {f : Bool → Bool → ℝ} (hf : ∀ u v, 0 ≤ f u v) : 0 ≤ mix a b f := by
  have ha₀ := ha.1
  have hb₀ := hb.1
  have ha₁ := sub_nonneg.mpr ha.2
  have hb₁ := sub_nonneg.mpr hb.2
  have h₀ := hf false false
  have h₁ := hf false true
  have h₂ := hf true false
  have h₃ := hf true true
  unfold mix
  positivity

private theorem mix_le_one {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    {f : Bool → Bool → ℝ} (hf : ∀ u v, f u v ≤ 1) : mix a b f ≤ 1 := by
  have h := mix_nonneg ha hb (f := fun u v => 1 - f u v) (fun u v => sub_nonneg.mpr (hf u v))
  have he : mix a b (fun u v => 1 - f u v) = 1 - mix a b f := by unfold mix; ring
  linarith

private theorem sum_oneMark_le_one {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : Measurable L)
    (hn : ∀ ω, 0 ≤ L ω) {c : ι → Ω → ℝ} (hc : ∀ i, Integrable (c i) P)
    (hc₀ : ∀ i ω, 0 ≤ c i ω) (hsum : ∀ ω, ∑ i, c i ω ≤ L ω) {μ : ℝ} (hμ : 0 ≤ μ) :
    ∑ i, oneMark P L (c i) μ ≤ 1 := by
  have he : Measurable (fun ω => Real.exp (-(μ * L ω))) := by fun_prop
  have hb (ω) : Real.exp (-(μ * L ω)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hμ (hn ω)))
  have hi (i) : Integrable (fun ω => μ * (c i ω * Real.exp (-(μ * L ω)))) P := by
    apply Integrable.const_mul
    apply (hc i).mono' ((hc i).aestronglyMeasurable.mul he.aestronglyMeasurable)
    exact ae_of_all _ fun ω => by
      change ‖c i ω * Real.exp (-(μ * L ω))‖ ≤ c i ω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc₀ i ω), abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (hc₀ i ω) (hb ω)
  unfold oneMark
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  calc
    _ ≤ ∫ _ : Ω, (1 : ℝ) ∂P := by
      apply integral_mono (integrable_finsetSum _ (fun i _ => hi i)) (integrable_const 1)
      intro ω
      simp only [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
      calc
        _ ≤ (μ * L ω) * Real.exp (-(μ * L ω)) := by gcongr; exact hsum ω
        _ ≤ 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          linarith [Real.add_one_le_exp (μ * L ω)]
    _ = 1 := by simp

/-- At every nonnegative rate the seven cells and the residual form a probability law,
including zero-length trees. Equation (2) is not used to obtain nonnegativity. -/
theorem Experiment.law_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (e : Experiment Ω) (hl : Integrable e.left.age P)
    (hr : Integrable e.right.age P)
    (ht : ∀ k ∈ Finset.Icc 2 4, Integrable (e.T k) P)
    (hT : ∀ k ∈ Finset.Icc 2 4, Measurable (e.T k))
    (ml : Measurable e.left.age) (mr : Measurable e.right.age)
    {μ : ℝ} (hμ : 0 ≤ μ) (p : Option Pattern) : 0 ≤ e.law P μ p := by
  have hm₂ := hT 2 (by decide)
  have hm₃ := hT 3 (by decide)
  have hm₄ := hT 4 (by decide)
  cases p with
  | some p =>
    simp only [law, single]
    apply mix_nonneg e.left.survival.property e.right.survival.property
    intro u v
    exact integral_nonneg fun ω => mul_nonneg hμ
      (mul_nonneg (e.cell_nonneg u v p ω) (Real.exp_pos _).le)
  | none =>
    apply sub_nonneg.mpr
    unfold single
    simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum]
    apply mix_le_one e.left.survival.property e.right.survival.property
      (f := fun u v => ∑ p, oneMark P (e.total u v) (e.cell u v p) μ)
    intro u v
    apply sum_oneMark_le_one P _ (e.total_nonneg u v) (e.integrable_cell P hl hr ht u v)
      (e.cell_nonneg u v) (e.sum_cell_le u v) hμ
    cases u <;> cases v <;> unfold Experiment.total <;> simp only [exposure] <;> fun_prop

/-- Poisson probability of two or more marks at mean `x ≥ 0`. -/
noncomputable def multiple (x : ℝ) : ℝ := 1 - (1 + x) * Real.exp (-x)

private theorem multiple_bounds (x : ℝ) :
    0 ≤ multiple x ∧ multiple x ≤ x * (1 - Real.exp (-x)) := by
  constructor
  · rw [multiple, sub_nonneg, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp x]
  · unfold multiple
    linarith [Real.add_one_le_exp (-x)]

/-- With a finite second moment of the total length the discarded probability is at most
`μ² E[L²]`. Unlike the little-o statement below, this quadratic bound uses a second moment. -/
theorem multiple_quadratic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {L : Ω → ℝ}
    (hL : Measurable L) (hn : ∀ ω, 0 ≤ L ω) (h₂ : Integrable (fun ω => L ω ^ 2) P)
    {μ : ℝ} (hμ : 0 ≤ μ) : (∫ ω, multiple (μ * L ω) ∂P) ≤ μ ^ 2 * ∫ ω, L ω ^ 2 ∂P := by
  have hb (ω : Ω) : multiple (μ * L ω) ≤ μ ^ 2 * L ω ^ 2 := by
    have hx := mul_nonneg hμ (hn ω)
    calc
      _ ≤ (μ * L ω) * (1 - Real.exp (-(μ * L ω))) := (multiple_bounds _).2
      _ ≤ (μ * L ω) * (μ * L ω) := by
        apply mul_le_mul_of_nonneg_left _ hx
        linarith [Real.add_one_le_exp (-(μ * L ω))]
      _ = _ := by ring
  rw [← integral_const_mul]
  have hi := h₂.const_mul (μ ^ 2)
  apply integral_mono _ hi hb
  apply hi.mono' (by unfold multiple; fun_prop)
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (multiple_bounds _).1]
    exact hb ω

/-- With merely integrable total length, the probability of multiple marks is little-o
of the rate. No second moment and no uniform bound on the tree lengths are required. -/
theorem multiple_slope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {L : Ω → ℝ}
    (hL : Measurable L) (hn : ∀ ω, 0 ≤ L ω) (hi : Integrable L P) :
    Tendsto (fun μ => (∫ ω, multiple (μ * L ω) ∂P) / μ) (𝓝[>] 0) (𝓝 0) := by
  have hbound {μ : ℝ} (hμ : 0 < μ) (ω : Ω) :
      multiple (μ * L ω) / μ ∈ Set.Icc 0 (L ω * (1 - Real.exp (-(μ * L ω)))) := by
    have h := multiple_bounds (μ * L ω)
    exact ⟨div_nonneg h.1 hμ.le, (div_le_iff₀ hμ).2 (by linarith only [h.2])⟩
  have h := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := 𝓝[>] (0 : ℝ))
    (F := fun μ ω => multiple (μ * L ω) / μ) (f := fun _ => (0 : ℝ)) L (by
      apply Eventually.of_forall
      intro μ
      unfold multiple
      fun_prop) (by
      filter_upwards [self_mem_nhdsWithin] with μ hμ
      apply ae_of_all
      intro ω
      have hb := hbound hμ ω
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2.trans (by nlinarith [mul_nonneg (hn ω) (Real.exp_pos (-(μ * L ω))).le]))
    hi (by
      apply ae_of_all
      intro ω
      have hcont : Continuous (fun μ : ℝ => L ω * (1 - Real.exp (-(μ * L ω)))) := by fun_prop
      have hc : Tendsto (fun μ : ℝ => L ω * (1 - Real.exp (-(μ * L ω)))) (𝓝[>] 0) (𝓝 0) := by
        simpa using hcont.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      · filter_upwards [self_mem_nhdsWithin] with μ hμ using (hbound hμ ω).1
      · filter_upwards [self_mem_nhdsWithin] with μ hμ using (hbound hμ ω).2)
  simpa only [integral_div, integral_zero] using h

/-- Probability of at least two marks anywhere on the augmented genealogy. -/
noncomputable def Experiment.multipleMass {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (P : Measure Ω) (μ : ℝ) : ℝ := mix e.left.survival e.right.survival fun u v =>
      ∫ ω, multiple (μ * e.total u v ω) ∂P

/-- Squeeze lemma for one scalar function between the single-hit and multiple-hit bounds.
These bounds alone do not define a joint observation law. For a scoring rule, outcomes
beyond the counted single hits are contained in the multiple-hit event.
In equation (2), `μ t₁`, `μ ν₁`, `τᵢ = μ E[T₄ᵢ]` etc. multiply
these slopes by the common per-generation rate. No independence across sites is needed for
this one-site marginal; the paper uses site independence for its composite likelihood. -/
theorem Experiment.pattern_probability_firstOrder {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (e : Experiment Ω) (hl : Integrable e.left.age P)
    (hr : Integrable e.right.age P)
    (ht : ∀ k ∈ Finset.Icc 2 4, Integrable (e.T k) P)
    (hT : ∀ k ∈ Finset.Icc 2 4, Measurable (e.T k))
    (ml : Measurable e.left.age) (mr : Measurable e.right.age)
    (p : Pattern) (obs : ℝ → ℝ) (hobs : ∀ μ > 0,
      e.single P p μ ≤ obs μ ∧ obs μ ≤ e.single P p μ + e.multipleMass P μ) :
    Tendsto (fun μ => obs μ / μ) (𝓝[>] 0)
      (𝓝 (holdingForm e.left.survival e.right.survival e.left.time e.right.time
        (∫ ω, e.left.age ω ∂P) (∫ ω, e.right.age ω ∂P) (fun k => ∫ ω, e.T k ω ∂P) p)) := by
  have hm₂ := hT 2 (by decide)
  have hm₃ := hT 3 (by decide)
  have hm₄ := hT 4 (by decide)
  have hi₂ := ht 2 (by decide)
  have hi₃ := ht 3 (by decide)
  have hi₄ := ht 4 (by decide)
  have hm (u v : Bool) := multiple_slope P (L := e.total u v)
    (by cases u <;> cases v <;> unfold total <;> simp only [exposure] <;> fun_prop)
    (e.total_nonneg u v) (by
      cases u <;> cases v <;> unfold total <;> dsimp [exposure] <;> fun_prop)
  have hm' : Tendsto (fun μ => e.multipleMass P μ / μ) (𝓝[>] 0) (𝓝 0) := by
    simpa [multipleMass, mix, add_div, mul_div_assoc] using
      (mix_tendsto (e.left.survival : ℝ) e.right.survival hm)
  have hs := e.single_slope P hl hr ht hT ml mr p
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs (by simpa using hs.add hm')
  · filter_upwards [self_mem_nhdsWithin] with μ hμ using div_le_div_of_nonneg_right
      (hobs μ hμ).1 (le_of_lt hμ)
  · filter_upwards [self_mem_nhdsWithin] with μ hμ
    simpa [add_div] using div_le_div_of_nonneg_right (hobs μ hμ).2 (le_of_lt hμ)

/-- The time-difference contrast of the *probabilities* divided by the common rate tends to
`t₁ - t₂`. As with the individual probabilities, this is not a finite-rate equality. -/
theorem Experiment.split_contrast_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (e : Experiment Ω) (hl : Integrable e.left.age P)
    (hr : Integrable e.right.age P) (ht : ∀ k ∈ Finset.Icc 2 4, Integrable (e.T k) P)
    (hT : ∀ k ∈ Finset.Icc 2 4, Measurable (e.T k))
    (ml : Measurable e.left.age) (mr : Measurable e.right.age)
    (obs : Pattern → ℝ → ℝ) (hobs : ∀ p μ, 0 < μ →
      e.single P p μ ≤ obs p μ ∧ obs p μ ≤ e.single P p μ + e.multipleMass P μ) :
    Tendsto (fun μ => ((obs .p10 μ - obs .p01 μ) / 2 + (obs .p20 μ - obs .p02 μ) +
      (obs .p21 μ - obs .p12 μ) / 2) / μ) (𝓝[>] 0) (𝓝 (e.left.time - e.right.time)) := by
  have h p := e.pattern_probability_firstOrder P hl hr ht hT ml mr p (obs p) (hobs p)
  have h' := (((h .p10).sub (h .p01)).div_const 2).add ((h .p20).sub (h .p02))
  have h'' := h'.add (((h .p21).sub (h .p12)).div_const 2)
  rw [time_difference e.left.survival e.right.survival e.left.time e.right.time
    (∫ ω, e.left.age ω ∂P) (∫ ω, e.right.age ω ∂P) (fun k => ∫ ω, e.T k ω ∂P)]
  apply h''.congr'
  exact .of_forall fun μ => by ring

/-- Given multiple hits, the scorer draws *one* output from a probability mass function on
seven count patterns and a residual. The kernel may depend measurably on the genealogy and
on both daughter flags. A family of such kernels can be chosen separately at each rate. -/
structure Scoring (Ω : Type*) [MeasurableSpace Ω] where
  allocate : Bool → Bool → Ω → PMF (Option Pattern)
  measurable : ∀ u v q, Measurable (fun ω => ((allocate u v ω) q).toReal)

/-- Regularity of the primitive durations, not a constraint on cell probabilities. -/
structure Experiment.Regular {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (P : Measure Ω) : Prop where
  left_int : Integrable e.left.age P
  right_int : Integrable e.right.age P
  times_int : ∀ k ∈ Finset.Icc 2 4, Integrable (e.T k) P
  times_meas : ∀ k ∈ Finset.Icc 2 4, Measurable (e.T k)
  left_meas : Measurable e.left.age
  right_meas : Measurable e.right.age

private theorem measurable_cell {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} (h : e.Regular P) (u v : Bool) (p : Pattern) : Measurable (e.cell u v p) := by
  have hl := h.left_meas
  have hr := h.right_meas
  have h₂ := h.times_meas 2 (by decide)
  have h₃ := h.times_meas 3 (by decide)
  have h₄ := h.times_meas 4 (by decide)
  unfold Experiment.cell conditional
  simp only [(four_spectrum _).1, (four_spectrum _).2.1, (four_spectrum _).2.2]
  cases p <;> cases u <;> cases v <;> dsimp [Pattern.counts, daughter] <;> fun_prop

private theorem measurable_total {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} (h : e.Regular P) (u v : Bool) : Measurable (e.total u v) := by
  have hl := h.left_meas
  have hr := h.right_meas
  have h₂ := h.times_meas 2 (by decide)
  have h₃ := h.times_meas 3 (by decide)
  have h₄ := h.times_meas 4 (by decide)
  cases u <;> cases v <;> unfold Experiment.total <;> dsimp [exposure] <;> fun_prop

/-- The length assigned to each single-hit outcome: a segregating hit is forced to its
cell, and the unused slots contribute their remaining length to the residual. -/
noncomputable def Experiment.singleLength {Ω : Type*} (e : Experiment Ω) (u v : Bool)
    (ω : Ω) : Option Pattern → ℝ
  | some p => e.cell u v p ω
  | none => e.total u v ω - ∑ p, e.cell u v p ω

/-- For a fixed genealogy and daughter flags, zero hits go to the residual, one hit follows
its observed count, and two or more hits are scored once according to `K`. The first two
terms in the residual distinguish no hit from a single hit that subsampling cannot see. -/
noncomputable def Experiment.scoreMass {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (K : Scoring Ω) (μ : ℝ) (u v : Bool) (ω : Ω) (q : Option Pattern) : ℝ :=
  let x := μ * e.total u v ω
  (if q = none then Real.exp (-x) else 0) + μ * (e.singleLength u v ω q * Real.exp (-x)) +
    multiple x * ((K.allocate u v ω) q).toReal

private theorem sum_pmf_real {ι : Type*} [Fintype ι] (a : PMF ι) : ∑ q, (a q).toReal = 1 := by
  have h := congrArg ENNReal.toReal a.tsum_coe
  simpa only [tsum_fintype, ENNReal.toReal_sum (fun q _ => a.apply_ne_top q),
    ENNReal.toReal_one] using h

/-- Each conditional scoring row is a single normalized distribution, not seven unrelated
marginals. Summing over the cells recovers the Poisson zero/one/multiple partition. -/
theorem Experiment.sum_scoreMass {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (K : Scoring Ω) (μ : ℝ) (u v : Bool) (ω : Ω) : ∑ q, e.scoreMass K μ u v ω q = 1 := by
  have hs : ∑ q, e.singleLength u v ω q = e.total u v ω := by
    rw [Fintype.sum_option]
    simp [singleLength]
  simp only [scoreMass, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_pmf_real, hs, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold multiple
  ring

/-- Every conditional score is nonnegative for a nonnegative rate. -/
theorem Experiment.scoreMass_nonneg {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (K : Scoring Ω) {μ : ℝ} (hμ : 0 ≤ μ) (u v : Bool) (ω : Ω) (q : Option Pattern) :
    0 ≤ e.scoreMass K μ u v ω q := by
  have hs : 0 ≤ e.singleLength u v ω q := by
    cases q with
    | none => exact sub_nonneg.mpr (e.sum_cell_le u v ω)
    | some p => exact e.cell_nonneg u v p ω
  have hm := (multiple_bounds (μ * e.total u v ω)).1
  unfold scoreMass
  split_ifs <;> positivity

private theorem measurable_scoreMass {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} (h : e.Regular P) (K : Scoring Ω) (μ : ℝ) (u v : Bool) (q : Option Pattern) :
    Measurable (fun ω => e.scoreMass K μ u v ω q) := by
  have hL := measurable_total h u v
  have hc := measurable_cell h u v
  have hK := K.measurable u v q
  have hs : Measurable (fun ω => e.singleLength u v ω q) := by
    cases q with
    | none => exact hL.sub (Finset.measurable_fun_sum _ fun p _ => hc p)
    | some p => exact hc p
  dsimp only [Experiment.scoreMass, multiple]
  split_ifs <;> exact Measurable.add (by fun_prop) (Measurable.mul (by fun_prop) hK)

private theorem unit_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ ω, 0 ≤ f ω)
    (hb : ∀ ω, f ω ≤ 1) : Integrable f P := by
  apply (integrable_const (μ := P) (1 : ℝ)).mono' hf.aestronglyMeasurable
  exact ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hn ω)] using hb ω

private theorem integrable_scoreMass {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P) (K : Scoring Ω)
    {μ : ℝ} (hμ : 0 ≤ μ) (u v : Bool) (q : Option Pattern) :
    Integrable (fun ω => e.scoreMass K μ u v ω q) P := by
  apply unit_integrable (measurable_scoreMass h K μ u v q)
    (fun ω => e.scoreMass_nonneg K hμ u v ω q)
  intro ω
  rw [← e.sum_scoreMass K μ u v ω]
  exact Finset.single_le_sum (fun j _ => e.scoreMass_nonneg K hμ u v ω j) (Finset.mem_univ q)

/-- Distribution of the common observed output after drawing the genealogy, the survival
flags and the score. `none` is a single residual, not a separate residual for each pattern. -/
noncomputable def Experiment.observed {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (P : Measure Ω) (K : Scoring Ω) (μ : ℝ) (q : Option Pattern) : ℝ :=
  mix e.left.survival e.right.survival fun u v => ∫ ω, e.scoreMass K μ u v ω q ∂P

/-- The observed output probabilities are nonnegative. -/
theorem Experiment.observed_nonneg {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (P : Measure Ω) (K : Scoring Ω) {μ : ℝ} (hμ : 0 ≤ μ) (q : Option Pattern) :
    0 ≤ e.observed P K μ q := by
  apply mix_nonneg e.left.survival.property e.right.survival.property
  exact fun u v => integral_nonneg fun ω => e.scoreMass_nonneg K hμ u v ω q

/-- The eight disjoint outputs (seven patterns and the residual) exhaust the experiment. -/
theorem Experiment.sum_observed {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P) (K : Scoring Ω)
    {μ : ℝ} (hμ : 0 ≤ μ) : ∑ q, e.observed P K μ q = 1 := by
  have hs (u v : Bool) : ∑ q, (∫ ω, e.scoreMass K μ u v ω q ∂P) = 1 := by
    rw [← integral_finsetSum _ (fun q _ => integrable_scoreMass h K hμ u v q)]
    simp [e.sum_scoreMass]
  simp only [observed, mix, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  ring

/-- The observed distribution as a mass function on mutually exclusive outcomes. Its values
are exactly the nonnegative real cell probabilities in `Experiment.observed`. -/
noncomputable def Experiment.observedPMF {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P) (K : Scoring Ω)
    {μ : ℝ} (hμ : 0 ≤ μ) : PMF (Option Pattern) :=
  PMF.ofFintype (fun q => ENNReal.ofReal (e.observed P K μ q)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => e.observed_nonneg P K hμ q),
      Experiment.sum_observed h K hμ, ENNReal.ofReal_one])

private theorem mix_mono {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    {f g : Bool → Bool → ℝ} (h : ∀ u v, f u v ≤ g u v) : mix a b f ≤ mix a b g := by
  have hd := mix_nonneg ha hb (f := fun u v => g u v - f u v) (fun u v => sub_nonneg.mpr (h u v))
  have he : mix a b (fun u v => g u v - f u v) = mix a b g - mix a b f := by unfold mix; ring
  linarith

/-- The simultaneous scoring law satisfies the small-rate envelope in each cell: only a
multiple hit can increase its mass beyond the forced single-hit event. -/
theorem Experiment.observed_envelope {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P) (K : Scoring Ω)
    {μ : ℝ} (hμ : 0 ≤ μ) (p : Pattern) : e.single P p μ ≤ e.observed P K μ (some p) ∧
      e.observed P K μ (some p) ≤ e.single P p μ + e.multipleMass P μ := by
  let s (u v : Bool) (ω : Ω) := μ * (e.cell u v p ω * Real.exp (-(μ * e.total u v ω)))
  let m (u v : Bool) (ω : Ω) := multiple (μ * e.total u v ω)
  have hd (u v : Bool) (ω : Ω) : e.scoreMass K μ u v ω (some p) = s u v ω +
      m u v ω * ((K.allocate u v ω) (some p)).toReal := by simp [scoreMass, singleLength, s, m]
  have hm₀ (u v : Bool) (ω : Ω) : 0 ≤ m u v ω := (multiple_bounds _).1
  have hm₁ (u v : Bool) (ω : Ω) : m u v ω ≤ 1 := by
    have hx := mul_nonneg hμ (e.total_nonneg u v ω)
    dsimp [m, multiple]
    exact sub_le_self _ (mul_nonneg (by linarith) (Real.exp_pos _).le)
  have bounds (u v : Bool) (ω : Ω) : s u v ω ≤ e.scoreMass K μ u v ω (some p) ∧
      e.scoreMass K μ u v ω (some p) ≤ s u v ω + m u v ω := by
    rw [hd]
    have hle := ENNReal.toReal_mono ENNReal.one_ne_top ((K.allocate u v ω).coe_le_one (some p))
    rw [ENNReal.toReal_one] at hle
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (hm₀ u v ω) ENNReal.toReal_nonneg)
    · exact add_le_add le_rfl (mul_le_of_le_one_right (hm₀ u v ω) hle)
  have si (u v : Bool) : Integrable (s u v) P := by
    have hL := measurable_total h u v
    have hc := measurable_cell h u v p
    have hsm : Measurable (s u v) := by dsimp [s]; fun_prop
    apply unit_integrable hsm
      (fun ω => mul_nonneg hμ (mul_nonneg (e.cell_nonneg u v p ω) (Real.exp_pos _).le))
    intro ω
    apply (bounds u v ω).1.trans
    rw [← e.sum_scoreMass K μ u v ω]
    exact Finset.single_le_sum (fun j _ => e.scoreMass_nonneg K hμ u v ω j) (Finset.mem_univ _)
  have mi (u v : Bool) : Integrable (m u v) P := by
    have hL := measurable_total h u v
    exact unit_integrable (by dsimp [m, multiple]; fun_prop) (hm₀ u v) (hm₁ u v)
  constructor
  · apply mix_mono e.left.survival.property e.right.survival.property
    exact fun u v => integral_mono (si u v) (integrable_scoreMass h K hμ u v _) (fun ω =>
      (bounds u v ω).1)
  · have hup (u v : Bool) : (∫ ω, e.scoreMass K μ u v ω (some p) ∂P) ≤
        (∫ ω, s u v ω ∂P) + ∫ ω, m u v ω ∂P := by
      rw [← integral_add (si u v) (mi u v)]
      exact integral_mono (integrable_scoreMass h K hμ u v _) ((si u v).add (mi u v))
        (fun ω => (bounds u v ω).2)
    apply (mix_mono e.left.survival.property e.right.survival.property hup).trans_eq
    unfold single multipleMass oneMark mix
    dsimp [s, m]
    ring

/-- All seven scored cells of the *same* finite distribution have the slopes of equation (2).
Multiple-hit allocation may even vary with the rate; no cellwise envelope is assumed. The
source does not specify how multiple events would be polarized at a finite per-site rate. -/
theorem Experiment.observed_firstOrder {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P) (K : ℝ → Scoring Ω) (p : Pattern) :
    Tendsto (fun μ => e.observed P (K μ) μ (some p) / μ) (𝓝[>] 0)
      (𝓝 (holdingForm e.left.survival e.right.survival e.left.time e.right.time
        (∫ ω, e.left.age ω ∂P) (∫ ω, e.right.age ω ∂P) (fun k => ∫ ω, e.T k ω ∂P) p)) :=
  e.pattern_probability_firstOrder P h.left_int h.right_int h.times_int h.times_meas
    h.left_meas h.right_meas p _ (fun μ hμ => Experiment.observed_envelope h (K μ) hμ.le p)

/-- The split-time contrast for observations drawn from the same scoring law. -/
theorem Experiment.observed_contrast_limit {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P) (K : ℝ → Scoring Ω) :
    let c := fun p μ => e.observed P (K μ) μ (some p)
    Tendsto (fun μ => ((c .p10 μ - c .p01 μ) / 2 + (c .p20 μ - c .p02 μ) +
      (c .p21 μ - c .p12 μ) / 2) / μ) (𝓝[>] 0) (𝓝 (e.left.time - e.right.time)) :=
  e.split_contrast_limit P h.left_int h.right_int h.times_int h.times_meas h.left_meas
    h.right_meas (fun p μ => e.observed P (K μ) μ (some p))
    (fun p μ hμ => Experiment.observed_envelope h (K μ) hμ.le p)

/-- Two distinct observed singleton probabilities cannot add to more than one. -/
theorem Experiment.observed_pair_le_one {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P) (K : Scoring Ω)
    {μ : ℝ} (hμ : 0 ≤ μ) {p q : Option Pattern} (hpq : p ≠ q) :
    e.observed P K μ p + e.observed P K μ q ≤ 1 := by
  rw [← Experiment.sum_observed h K hμ]
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({p, q} : Finset _))
    (fun r _ _ => e.observed_nonneg P K hμ r)
  simpa [hpq] using hsub

end Domains.Biology.PopulationGenetics.PairedSample
