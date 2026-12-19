/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.Regret
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Tactic

/-!
# Expected expert regret under fair binary losses

The expert count stays fixed while the number of rounds increases. Regret compares the learner's
play-weighted loss with the lowest cumulative loss of a single expert. The limiting constant
is an expectation under a product of standard normal laws, not a limit in the number of experts.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, Proposition 18.3.8, equation (18.10), pp. 320–321.
The source gives the fixed-expert-count asymptotic for independent fair binary costs. The
precise limits for the probability-space formulations in this file are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairLossRegret

open ProbabilityTheory MeasureTheory Measure Regret Convexity Real Filter Finset Set
open scoped Topology unitInterval

noncomputable section

private abbrev coin := bernoulliMeasure true false (⟨1 / 2, by constructor <;> norm_num⟩ : I)
private abbrev pathLaw := Measure.infinitePi (fun _ : ℕ => coin)
private abbrev G := gaussianReal 0 1

/-- **Fair loss array.** Every expert has an infinite sequence of fair bits; the expert paths
are independent. A true bit costs one and a false bit costs zero.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, Proposition 18.3.8, p. 320.
The book states independence across times and experts with equiprobable binary costs. The
infinite product-path encoding is defined here. -/
def lossLaw (n : ℕ) : Measure (Fin n → ℕ → Bool) :=
  Measure.pi fun _ => Measure.infinitePi fun _ : ℕ =>
    bernoulliMeasure true false (⟨1 / 2, by constructor <;> norm_num⟩ : I)

instance (n : ℕ) : IsProbabilityMeasure (lossLaw n) := by unfold lossLaw; infer_instance

private abbrev cost (b : Bool) : ℝ := if b then 1 else 0
private def signBit (b : Bool) : ℝ := 1 - 2 * cost b
private def Z (t : ℕ) (s : ℕ → Bool) := signBit (s t)
private def walk (T : ℕ) (s : ℕ → Bool) := (√T)⁻¹ * ∑ t ∈ range T, Z t s

private theorem bitLaw (t : ℕ) : HasLaw (fun s : ℕ → Bool => s t) coin pathLaw :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => coin) t).hasLaw

private theorem measZ (t : ℕ) : Measurable (Z t) :=
  (Measurable.of_discrete : Measurable signBit).comp (measurable_pi_apply t)

private theorem walk_meas (T : ℕ) : Measurable (walk T) :=
  (Finset.measurable_fun_sum _ fun t _ => measZ t).const_mul _

private theorem zmean (t : ℕ) : ∫ s, Z t s ∂pathLaw = 0 := by
  have h := (bitLaw t).integral_comp (f := signBit) Measurable.of_discrete.aestronglyMeasurable
  change (∫ s, Z t s ∂pathLaw) = _ at h
  rw [h, integral_bernoulliMeasure]; norm_num [signBit]

private theorem zsq (t : ℕ) (s : ℕ → Bool) : (Z t s)^2 = 1 := by
  simp only [Z, signBit]; cases s t <;> norm_num

private theorem lpZ (t : ℕ) : MemLp (Z t) 2 pathLaw :=
  (memLp_two_iff_integrable_sq (measZ t).aestronglyMeasurable).2 (by simp [zsq])

private theorem indepZ : iIndepFun Z pathLaw :=
  iIndepFun_infinitePi (X := fun _ => signBit) (fun _ => Measurable.of_discrete)

private theorem lpWalk (T : ℕ) : MemLp (walk T) 2 pathLaw :=
  (memLp_finsetSum (range T) fun t _ => lpZ t).const_mul _

private theorem walk_second (T : ℕ) : (∫ s, walk T s ^ 2 ∂pathLaw) ≤ 1 := by
  have hm : ∫ s, walk T s ∂pathLaw = 0 := by
    unfold walk
    rw [integral_const_mul, integral_finsetSum _ fun t _ => (lpZ t).integrable (by simp)]
    simp [zmean]
  have hv (t : ℕ) : Var[Z t; pathLaw] = 1 := by
    rw [variance_eq_sub (lpZ t), zmean]; simp [Pi.pow_apply, zsq]
  have he : walk T = fun s => (√T)⁻¹ * (∑ t ∈ range T, Z t) s := by ext; simp [walk]
  have h := variance_eq_sub (lpWalk T)
  rw [hm, zero_pow (by decide), sub_zero] at h
  conv_lhs at h => rw [he, variance_const_mul, IndepFun.variance_sum (fun t _ => lpZ t)
    (fun _ _ _ _ hij => indepZ.indepFun hij)]
  simp only [hv, sum_const, card_range, nsmul_eq_mul, mul_one, inv_pow, sq_sqrt (Nat.cast_nonneg _),
    Pi.pow_apply] at h
  rw [← h]; by_cases hT : T = 0 <;> simp [hT]

private def marginal (T : ℕ) : ProbabilityMeasure ℝ :=
  ⟨pathLaw.map (walk T), inferInstance⟩

private theorem marginal_clt :
    Tendsto marginal atTop (𝓝 (⟨G, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  have h := tendstoInDistribution_inv_sqrt_mul_sum (Y := id) (P' := G) (X := Z) HasLaw.id
    (zmean 0) (by simp [Pi.pow_apply, zsq]) indepZ
    (fun t => ((bitLaw t).identDistrib (bitLaw 0)).comp (Measurable.of_discrete (f := signBit)))
  have hh := h.tendsto
  change Tendsto marginal atTop (𝓝 (⟨G.map id, inferInstance⟩ : ProbabilityMeasure ℝ)) at hh
  simpa only [Measure.map_id] using hh

private abbrev mx {n : ℕ} (x : Fin n → ℝ) := ⨆ i, x i

private theorem contMax (n : ℕ) [NeZero n] : Continuous (mx (n := n)) := by
  have h := Continuous.finset_sup' (s := (univ : Finset (Fin n))) univ_nonempty
    (fun i _ => (continuous_apply i : Continuous (fun x : Fin n → ℝ => x i)))
  exact h.congr fun x => by rw [Finset.sup'_apply, Finset.sup'_univ_eq_ciSup]

private def clip (R x : ℝ) := max (-R) (min R x)

private theorem clip_error (R x : ℝ) (hR : 0 < R) : |x - clip R x| ≤ x ^ 2 / R := by
  unfold clip
  rcases le_total x (-R) with hx | hx
  · rw [min_eq_right (by linarith), max_eq_left hx, abs_of_nonpos (by linarith), le_div_iff₀ hR]
    nlinarith [mul_nonneg (show 0 ≤ -x-R by linarith) (show 0 ≤ -x by linarith)]
  · rcases le_total x R with hx' | hx'
    · rw [min_eq_right hx', max_eq_right hx, sub_self, abs_zero]; positivity
    · rw [min_eq_left hx', max_eq_right (by linarith), abs_of_nonneg (by linarith), le_div_iff₀ hR]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ x by linarith)]

private theorem trunc_error (n : ℕ) [NeZero n] (ν : ProbabilityMeasure ℝ)
    (h2 : Integrable (fun x : ℝ => x ^ 2) ν.toMeasure) (hb : (∫ x, x ^ 2 ∂ν.toMeasure) ≤ 1)
    (R : ℝ) (hR : 0 < R) :
    let μ := Measure.pi (fun _ : Fin n => ν.toMeasure)
    dist (∫ x, mx x ∂μ) (∫ x, clip R (mx x) ∂μ) ≤ n / R := by
  intro μ
  have ev i := measurePreserving_eval (fun _ : Fin n => ν.toMeasure) i
  have hs i : Integrable (fun x : Fin n → ℝ => (x i)^2) μ := (ev i).integrable_comp_of_integrable h2
  have hi : Integrable id ν.toMeasure :=
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2).integrable (by simp)
  have hm : Integrable (mx (n := n)) μ := by
    have hsum := integrable_finsetSum univ fun i _ =>
      ((ev i).integrable_comp_of_integrable hi).abs
    apply hsum.mono'
      (contMax n).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    obtain ⟨i, h⟩ := exists_eq_ciSup_of_finite (f := x)
    change |mx x| ≤ ∑ j, |x j|
    rw [show mx x = x i from h.symm]
    exact single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have hc : Integrable (fun x => clip R (mx x)) μ :=
    (integrable_const (-R)).sup ((integrable_const R).inf hm)
  have hpoint (x : Fin n → ℝ) : |mx x - clip R (mx x)| ≤ (∑ i, (x i)^2) / R := by
    obtain ⟨i, h⟩ := exists_eq_ciSup_of_finite (f := x)
    apply (clip_error R _ hR).trans
    rw [show mx x = x i from h.symm]
    exact div_le_div_of_nonneg_right (single_le_sum (f := fun j => (x j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)) hR.le
  rw [Real.dist_eq, ← integral_sub hm hc]
  calc _ ≤ ∫ x, |mx x - clip R (mx x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (∑ i, (x i)^2) / R ∂μ := integral_mono (hm.sub hc).abs
      ((integrable_finsetSum _ fun i _ => hs i).div_const R) hpoint
    _ ≤ _ := by
      rw [integral_div, integral_finsetSum _ fun i _ => hs i]
      apply div_le_div_of_nonneg_right _ hR.le
      calc _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
              refine sum_le_sum fun i _ => ?_
              exact ((ev i).hasLaw.integral_comp (f := fun x : ℝ => x^2) (by fun_prop)).trans_le hb
        _ = _ := by simp

private theorem max_clt (n : ℕ) [NeZero n] :
    Tendsto (fun T => ∫ x, mx x ∂Measure.pi (fun _ : Fin n => (marginal T).toMeasure)) atTop
      (𝓝 (∫ x, mx x ∂Measure.pi (fun _ : Fin n => G))) := by
  let ν : ProbabilityMeasure ℝ := ⟨G, inferInstance⟩
  have joint := ProbabilityMeasure.continuous_pi.tendsto (fun _ : Fin n => ν) |>.comp
    (tendsto_pi_nhds.mpr (fun _ : Fin n => marginal_clt))
  have h2 T : Integrable (fun x : ℝ => x^2) (marginal T).toMeasure :=
    (integrable_map_measure (by fun_prop) (walk_meas T).aemeasurable).2 (lpWalk T).integrable_sq
  have hb T : (∫ x, x^2 ∂(marginal T).toMeasure) ≤ 1 := by
    change (∫ x, x^2 ∂pathLaw.map (walk T)) ≤ 1
    rw [integral_map (walk_meas T).aemeasurable (by fun_prop)]; exact walk_second T
  have hg : MemLp id 2 G := memLp_id_gaussianReal 2
  have hg2 : (∫ x : ℝ, x^2 ∂G) = 1 := by
    have hh := variance_eq_sub hg
    simpa [Pi.pow_apply, variance_id_gaussianReal, integral_id_gaussianReal] using hh.symm
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R, hR⟩ := exists_gt (max 0 (3 * n / ε : ℝ))
  have hpos := (le_max_left _ _).trans_lt hR
  have herr : (n : ℝ)/R < ε/3 := by
    have := (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hR)
    apply (div_lt_iff₀ hpos).2; linarith
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Fin n → ℝ => clip R (mx x))
    (continuous_const.max (continuous_const.min (contMax n))) R (fun x => by
      change |max (-R) (min R (mx x))| ≤ R
      exact abs_le.mpr ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩)
  have hf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp joint f
  filter_upwards [Metric.tendsto_nhds.mp hf (ε/3) (by positivity)] with T hT
  have e1 := trunc_error n (marginal T) (h2 T) (hb T) R hpos
  have e2 := trunc_error n ν hg.integrable_sq hg2.le R hpos
  let A := Measure.pi (fun _ : Fin n => (marginal T).toMeasure)
  let B := Measure.pi (fun _ : Fin n => G)
  change dist (∫ x, f x ∂A) (∫ x, f x ∂B) < ε/3 at hT
  change dist (∫ x, mx x ∂A) (∫ x, f x ∂A) ≤ _ at e1
  change dist (∫ x, mx x ∂B) (∫ x, f x ∂B) ≤ _ at e2
  rw [dist_comm] at e2
  exact (dist_triangle4 _ (∫ x, f x ∂A) (∫ x, f x ∂B) _).trans_lt (by linarith)

variable {n : ℕ} [NeZero n]

/-- **External regret on a binary loss record.** The first $T$ mixed plays are scored on their
corresponding binary costs, using one fixed expert over those rounds as comparator.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, Definitions 18.3.2 and 18.3.4 and Proposition 18.3.8.
The book defines regret against the single best expert in hindsight. This pathwise function of
a prefix of an infinite bit array is defined here. -/
def regretOn (T : ℕ) (w : ℕ → StdSimplex ℝ (Fin n)) (b : Fin n → ℕ → Bool) : ℝ :=
  externalRegret (fun t : Fin T => (w t.val).weights) (fun t i => if b i t.val then 1 else 0)

private abbrev played (T : ℕ) (w : ℕ → StdSimplex ℝ (Fin n)) (b : Fin n → ℕ → Bool) :=
  expectedLoss (fun t : Fin T => (w t.val).weights) (fun t i => cost (b i t.val))

private theorem regret_decomp (T : ℕ) (w : ℕ → StdSimplex ℝ (Fin n)) (b : Fin n → ℕ → Bool) :
    regretOn T w b / √T = (played T w b - T / 2) / √T + mx (fun i => walk T (b i)) / 2 := by
  let L := cumulativeLoss (fun (t : Fin T) (i : Fin n) => cost (b i t.val))
  let m := univ.inf' univ_nonempty L
  have hw i : walk T (b i) = (T - 2 * L i) / √T := by
    simp only [walk, Z, signBit, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
      ← mul_sum, L, cumulativeLoss, div_eq_inv_mul]
    rw [Fin.sum_univ_eq_sum_range (fun s => cost (b i s)) T]
  obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' univ_nonempty L
  have hM : mx (fun i => walk T (b i)) = (T - 2*m) / √T := by
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · change walk T (b i) ≤ _
      rw [hw]
      apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
      have hl : m ≤ L i := inf'_le _ (mem_univ i)
      linarith
    · have hh := Finite.le_ciSup (fun i => walk T (b i)) j
      rwa [hw, ← hj] at hh
  rw [hM]
  change (played T w b - m) / √T = _
  ring

private theorem max_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : Fin n → Ω → ℝ} (hu : ∀ i, Integrable (u i) P) : Integrable (fun ω => ⨆ i, u i ω) P := by
  apply (integrable_finsetSum univ fun i _ => (hu i).abs).mono'
    ((AEMeasurable.iSup fun i => (hu i).aemeasurable).aestronglyMeasurable)
  apply ae_of_all
  intro ω
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i => u i ω)
  rw [Real.norm_eq_abs, ← hj]
  exact single_le_sum (f := fun i => |u i ω|) (fun _ _ => abs_nonneg _) (mem_univ j)

/-- **Fixed-expert regret under fresh fair losses.** For a fixed nonempty finite expert set,
suppose the binary loss array has the fair product law. The random play may use auxiliary
randomness: for every round and expert, the play weight agrees almost surely with a measurable
function and is independent of that expert's current loss bit. Mean external regret divided
by $\sqrt{T}$ tends to half the mean maximum of independent standard normals, one for each
expert.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, Proposition 18.3.8, equation (18.10), pp. 320–321. The formulation via
independence of current weights and costs is proved here. -/
theorem tendsto_regret_of_indep_play {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (B : Ω → Fin n → ℕ → Bool) (hB : HasLaw B (lossLaw n) P)
    (W : ℕ → Ω → StdSimplex ℝ (Fin n)) (hW : ∀ t i, AEMeasurable (fun ω => (W t ω).weights i) P)
    (hfresh : ∀ t i, IndepFun (fun ω => (W t ω).weights i) (fun ω => B ω i t) P) :
    Tendsto (fun T : ℕ => (∫ ω, regretOn T (fun t => W t ω) (B ω) ∂P) / √T) atTop
      (𝓝 ((∫ x, ⨆ i : Fin n, x i ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) / 2)) := by
  let w t i ω := (W t ω).weights i
  let l t i ω := cost (B ω i t)
  have hpath (i : Fin n) : HasLaw (fun ω => B ω i) pathLaw P :=
    (measurePreserving_eval (fun _ : Fin n => pathLaw) i).hasLaw.comp hB
  have hbit t i := (bitLaw t).comp (hpath i)
  have hw t i : Integrable (w t i) P := by
    apply (integrable_const (1 : ℝ)).mono' (hW t i).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    change |(W t ω).weights i| ≤ 1
    rw [abs_of_nonneg ((W t ω).nonneg i)]
    exact StdSimplex.weights_apply_le_one _ _
  have hl t i : Integrable (l t i) P := by
    have hm : AEMeasurable (l t i) P :=
      (Measurable.of_discrete (f := fun b : Bool => cost b)).comp_aemeasurable
        (hbit t i).aemeasurable
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    exact ae_of_all _ fun ω => by change |cost (B ω i t)| ≤ 1; cases B ω i t <;> norm_num [cost]
  have hind t i : IndepFun (w t i) (l t i) P :=
    (hfresh t i).comp measurable_id (Measurable.of_discrete (f := fun b : Bool => cost b))
  have hwl t i : Integrable (fun ω => w t i ω * l t i ω) P :=
    (hind t i).integrable_mul (hw t i) (hl t i)
  have hmean t i : ∫ ω, l t i ω ∂P = 1/2 := by
    have h := (hbit t i).integral_comp (f := fun b : Bool => cost b)
      Measurable.of_discrete.aestronglyMeasurable
    change (∫ ω, l t i ω ∂P) = _ at h
    rw [h, integral_bernoulliMeasure]; norm_num
  have hround t : ∫ ω, ∑ i, w t i ω * l t i ω ∂P = 1/2 := by
    rw [integral_finsetSum _ fun i _ => hwl t i]
    have he i : (∫ ω, w t i ω * l t i ω ∂P) = (∫ ω, w t i ω ∂P) * (1/2) := by
      rw [← hmean t i]
      exact (hind t i).integral_mul_eq_mul_integral (hw t i).aestronglyMeasurable
        (hl t i).aestronglyMeasurable
    simp only [he, ← sum_mul, ← integral_finsetSum _ (fun i _ => hw t i), w,
      StdSimplex.total_of_fintype, integral_const, probReal_univ, one_smul, one_mul]
  apply (max_clt n |>.div_const 2).congr fun T => ?_
  let S ω := fun i => walk T (B ω i)
  have hwalk : HasLaw (fun (b : Fin n → ℕ → Bool) i => walk T (b i))
      (Measure.pi fun _ : Fin n => (marginal T).toMeasure) (lossLaw n) := by
    apply iIndepFun.hasLaw_pi
    · intro i
      exact (hasLaw_map (walk_meas T).aemeasurable).comp
        (measurePreserving_eval (fun _ : Fin n => pathLaw) i).hasLaw
    · exact iIndepFun_pi (fun _ => (walk_meas T).aemeasurable)
  have hj := hwalk.comp hB
  have hint i : Integrable (fun ω => S ω i) P :=
    (((hpath i).identDistrib HasLaw.id).comp (walk_meas T)).integrable_iff.mpr
      ((lpWalk T).integrable (by simp))
  have hmx := max_integrable hint
  let L ω := played T (fun t => W t ω) (B ω)
  have hL : Integrable L P := integrable_finsetSum univ (fun t _ =>
    integrable_finsetSum univ (fun i _ => hwl (t : Fin T).val i))
  have hEL : ∫ ω, L ω ∂P = T/2 := by
    change (∫ ω, ∑ t : Fin T, ∑ i, w t.val i ω * l t.val i ω ∂P) = _
    rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun i _ => hwl _ i]
    simp [hround]; ring
  symm
  rw [← integral_div (μ := P)]
  simp_rw [regret_decomp]
  change (∫ ω, (L ω - T/2)/√T + mx (S ω)/2 ∂P) = _
  have hA : Integrable (fun ω => (L ω - T/2) / √T) P :=
    (hL.sub (integrable_const _)).div_const _
  have hC : Integrable (fun ω => mx (S ω) / 2) P := hmx.div_const _
  rw [integral_add hA hC, integral_div,
    integral_sub hL (integrable_const _), hEL, integral_const, probReal_univ, one_smul,
    sub_self, zero_div, zero_add, integral_div]
  exact congrArg (· / 2) (hj.integral_comp (f := mx) (contMax n).aestronglyMeasurable)

omit [NeZero n] in
private theorem history_fresh (t : ℕ) (i : Fin n)
    (f : (Fin t → Fin n → Bool) → ℝ) :
    IndepFun (fun b => f (fun s j => b j s.val)) (fun b => b i t) (lossLaw n) := by
  let A : Set (Fin n × ℕ) := {p | p.2 < t}
  let U : Set (Fin n × ℕ) := {(i,t)}
  have hind : iIndepFun (fun (p : Fin n × ℕ) (b : Fin n → ℕ → Bool) => b p.1 p.2) (lossLaw n) := by
    simpa only [lossLaw, Measure.infinitePi_eq_pi] using
      iIndepFun_uncurry_infinitePi' (X := fun _ _ (b : Bool) => b)
        (fun (_ : Fin n) (_ : ℕ) => coin) (fun _ _ => measurable_id)
  have hdis : Disjoint A U := by simp [A, U]
  have h := hind.indepFun_set A U hdis (fun p => (measurable_pi_apply p.2).comp
    (measurable_pi_apply p.1))
  let past (b : A → Bool) (s : Fin t) (j : Fin n) := b ⟨(j,s.val), s.isLt⟩
  have hm : Measurable past := Measurable.of_eval fun s => Measurable.of_eval fun j =>
    measurable_pi_apply _
  exact h.comp ((measurable_of_finite f).comp hm) (measurable_pi_apply (⟨(i,t), rfl⟩ : U))

/-- **Asymptotic regret of a history-dependent learner.** At round $t$ the learner may choose
any action distribution as a function of the full loss record before $t$. For independent
fair binary costs and a fixed nonempty expert set, its mean external regret divided by
$\sqrt{T}$ converges to half the expected largest coordinate of a standard Gaussian product.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, Proposition 18.3.8, equation (18.10), pp. 320–321.
The proposition states a fixed-expert-count asymptotic as the number of rounds grows. The
normalized limit on the infinite product law for explicit finite-history policies is proved
here. -/
theorem tendsto_causal_regret (D : (t : ℕ) → (Fin t → Fin n → Bool) → StdSimplex ℝ (Fin n)) :
    Tendsto (fun T : ℕ => (∫ b, regretOn T (fun t => D t (fun s j => b j s.val)) b ∂lossLaw n)
      / √T) atTop
      (𝓝 ((∫ x, ⨆ i : Fin n, x i ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) / 2)) := by
  apply tendsto_regret_of_indep_play (B := id) (P := lossLaw n) HasLaw.id
    (fun t b => D t (fun s j => b j s.val))
  · intro t i
    exact ((measurable_of_finite (fun h => (D t h).weights i)).comp <|
      Measurable.of_eval fun s => Measurable.of_eval fun j =>
        (measurable_pi_apply s.val).comp (measurable_pi_apply j)).aemeasurable
  · exact fun t i => history_fresh t i (fun h => (D t h).weights i)

end
end MathlibExt.GameTheory.FairLossRegret
