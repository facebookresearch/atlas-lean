/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

import MathlibExt.Probability.SqMartingaleConvergence
import MathlibExt.Analysis.Series.Kronecker
import Mathlib.Tactic

/-! # Rank-one mean matrices in a two-state Markov environment -/

@[expose] public section

namespace WantedExt.Biology.RankOneMarkovLyapunovWanted

open MeasureTheory
open scoped Matrix.Norms.Operator

/-- In state order 0,1 (environments 1,2), return entry (e,f) of the matrix with rows (1−s₁,s₁)
and (s₂,1−s₂). On the parameter range of Definition 2.3 these are the environmental transition
probabilities. -/
def environmentTransition (s₁ s₂ : ℝ) (e f : Fin 2) : ℝ :=
  if e = 0 then (if f = 0 then 1 - s₁ else s₁)
  else (if f = 0 then s₂ else 1 - s₂)

/-- At state 0 return s₂/(s₁+s₂); at state 1 return s₁/(s₁+s₂). Both values are zero if
s₁+s₂=0. On the parameter range of Definition 2.3 these are the stationary weights. -/
noncomputable def environmentWeight (s₁ s₂ : ℝ) (e : Fin 2) : ℝ :=
  if e = 0 then s₂ / (s₁ + s₂) else s₁ / (s₁ + s₂)

/-- The ordered product from generation 1 through generation `n`; the empty product is 1. -/
noncomputable def meanMatrixProduct {p : ℕ}
    (M : Fin 2 → Matrix (Fin p) (Fin p) ℝ) (i : ℕ → Fin 2) (n : ℕ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (List.ofFn (fun k : Fin n => M (i (k.val + 1)))).prod

end WantedExt.Biology.RankOneMarkovLyapunovWanted
end

namespace WantedExt.Biology.RankOneMarkovLyapunovWanted
open MeasureTheory
open scoped Matrix.Norms.Operator
open Filter Topology Matrix Finset Set
open scoped ENNReal

private abbrev S := Fin 2
private abbrev Hist (n : ℕ) := Fin (n + 1) → S

private def hist {Ω : Type*} (I : ℕ → Ω → S) (n : ℕ) (ω : Ω) : Hist n :=
  fun k => I k ω

private def past {Ω : Type*} [m : MeasurableSpace Ω] (I : ℕ → Ω → S)
    (hm : ∀ n, Measurable (I n)) : Filtration ℕ m where
  seq n := MeasurableSpace.comap (hist I n) inferInstance
  le' n := (Measurable.of_eval fun k : Fin (n + 1) => hm k.val).comap_le
  mono' := by
    intro n l h
    let restrict (x : Hist l) : Hist n := fun k => x ⟨k, by omega⟩
    change MeasurableSpace.comap (restrict ∘ hist I l) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.of_discrete (f := restrict)).comap_le

section
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : ℕ → Ω → Fin 2}

omit [IsProbabilityMeasure μ] in
private lemma atom_step {w : S → ℝ} {P : S → S → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hP : ∀ i j, 0 ≤ P i j) (law : ∀ n (i : ℕ → S), μ {ω | ∀ k ≤ n, I k ω = i k} =
      ENNReal.ofReal (w (i 0) * ∏ k ∈ range n, P (i k) (i (k + 1))))
    (n : ℕ) (x : Hist n) (j : S) :
    μ.real {ω | hist I n ω = x ∧ I (n + 1) ω = j} =
      μ.real {ω | hist I n ω = x} * P (x (Fin.last n)) j := by
  let i (k : ℕ) := if h : k ≤ n then x ⟨k, by omega⟩ else j
  have iff_old (ω : Ω) : hist I n ω = x ↔ ∀ k ≤ n, I k ω = i k := by
    constructor
    · intro h k hk
      simpa [i, hk, hist] using congrFun h ⟨k, by omega⟩
    · intro h; funext k; simpa [i, Nat.le_of_lt_succ k.isLt, hist] using h k (by omega)
  have iff_new (ω : Ω) : (hist I n ω = x ∧ I (n + 1) ω = j) ↔ ∀ k ≤ n + 1, I k ω = i k := by
    rw [iff_old]
    constructor
    · rintro ⟨h, h'⟩ k hk
      by_cases e : k ≤ n
      · exact h k e
      · have : k = n + 1 := by omega
        subst k; simpa [i] using h'
    · intro h; exact ⟨fun k hk => h k (by omega), by simpa [i] using h (n + 1) le_rfl⟩
  simp_rw [measureReal_def, iff_new, iff_old, law, prod_range_succ]
  have hp : 0 ≤ ∏ k ∈ range n, P (i k) (i (k + 1)) := prod_nonneg fun _ _ => hP _ _
  rw [ENNReal.toReal_ofReal (mul_nonneg (hw _) (mul_nonneg hp (hP _ _))),
    ENNReal.toReal_ofReal (mul_nonneg (hw _) hp)]
  simp [i, mul_assoc, Fin.last]

-- A bounded reward whose conditional mean is zero in either state is a martingale
-- difference on the observed history. Integrate over a history event by appending one state.
private lemma centered_average (hm : ∀ n, Measurable (I n)) {P : S → S → ℝ}
    (step : ∀ n (x : Hist n) j, μ.real {ω | hist I n ω = x ∧ I (n + 1) ω = j} =
      μ.real {ω | hist I n ω = x} * P (x (Fin.last n)) j)
    (g : S → S → ℝ) (hz : ∀ i, ∑ j, P i j * g i j = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (∑ k ∈ range n, g (I k ω) (I (k + 1) ω)) / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
  classical
  let ℱ := past I hm
  let e (n : ℕ) (ω : Ω) := g (I n ω) (I (n + 1) ω)
  obtain ⟨K, hK⟩ := Finite.exists_le (fun p : S × S => |g p.1 p.2|)
  have bound (n) : ∀ᵐ ω ∂μ, |e n ω| ≤ K := ae_of_all _ fun ω => hK (I n ω, I (n + 1) ω)
  have adap (n) : StronglyMeasurable[ℱ (n + 1)] (e n) := by
    let f (x : Hist (n + 1)) := g (x (Fin.last n).castSucc) (x (Fin.last (n + 1)))
    exact (Measurable.of_discrete (f := f) |>.comp (measurable_iff_comap_le.mpr le_rfl :
      Measurable[ℱ (n + 1)] (hist I (n + 1)))).stronglyMeasurable
  have ce (n) : μ[e n | ℱ n] =ᵐ[μ] 0 := by
    have hi : Integrable (e n) μ := Integrable.of_bound
      ((adap n).mono (ℱ.le _)).aestronglyMeasurable K (bound n)
    apply Filter.EventuallyEq.symm
    apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) hi
      (fun _ _ _ => (integrable_zero _ _ _).integrableOn) _
      stronglyMeasurable_zero.aestronglyMeasurable
    rintro _ ⟨t, ht, rfl⟩ _
    simp only [Pi.zero_apply, integral_zero]; symm
    let Y (ω : Ω) := (hist I n ω, I (n + 1) ω)
    have hx : Measurable (hist I n) := Measurable.of_eval (fun k : Fin (n + 1) => hm k.val)
    have hY : Measurable Y := hx.prodMk (hm _)
    let F (y : Hist n × S) : ℝ := if y.1 ∈ t then g (y.1 (Fin.last n)) y.2 else 0
    rw [← integral_indicator (ht.preimage hx)]
    change (∫ ω, (hist I n ⁻¹' t).indicator (e n) ω ∂μ) = 0
    have eq (ω) : (hist I n ⁻¹' t).indicator (e n) ω = F (Y ω) := by
      by_cases h : hist I n ω ∈ t <;> simp [F, Y, h, e, hist] at *
    simp_rw [eq]
    rw [← integral_map hY.aemeasurable (Measurable.of_discrete (f := F)).aestronglyMeasurable,
      integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    apply sum_eq_zero; intro x _
    have mass (j : S) :
        (μ.map Y).real {(x, j)} = μ.real {ω | hist I n ω = x} * P (x (Fin.last n)) j := by
      rw [measureReal_def, Measure.map_apply hY (measurableSet_singleton _)]
      have B : Y ⁻¹' {(x, j)} = {ω | hist I n ω = x ∧ I (n + 1) ω = j} := by
        ext ω; simp [Y]
      rw [B]
      exact step n x j
    simp only [mass, smul_eq_mul, F, mul_assoc]
    by_cases h : x ∈ t
    · simp [h, ← mul_sum, hz]
    · simp [h]
  filter_upwards [ae_exists_tendsto_sum_div_succ ℱ adap bound ce] with ω hω
  obtain ⟨l, hl⟩ := hω
  have lim := MetaMathlibExt.tendsto_sum_range_mul_div_of_tendsto
    (b := fun k : ℕ => (k : ℝ) + 1) (x := fun k => e k ω / ((k : ℝ) + 1))
    (fun _ _ h => add_le_add_left (Nat.cast_le.mpr h) _)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) hl
  have cancel (k : ℕ) : ((k : ℝ) + 1) * (e k ω / ((k : ℝ) + 1)) = e k ω := by field_simp
  simpa only [cancel] using lim

private lemma bounded_div {f : ℕ → ℝ} {K : ℝ} (hf : ∀ n, |f n| ≤ K) :
    Tendsto (fun n => f n / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat K).comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero_norm (a := fun n : ℕ => K / ((n : ℝ) + 1)) _
    (by simpa [Function.comp_def] using h)
  intro n; rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
  gcongr; exact hf n

private lemma edge_average {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hm : ∀ n, Measurable (I n))
    (step : ∀ n (x : Hist n) j, μ.real {ω | hist I n ω = x ∧ I (n + 1) ω = j} =
      μ.real {ω | hist I n ω = x} * environmentTransition s t (x (Fin.last n)) j)
    (g : S → S → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (∑ k ∈ range n, g (I k ω) (I (k + 1) ω)) / ((n : ℝ) + 1))
      atTop (𝓝 (t / (s + t) * ((1 - s) * g 0 0 + s * g 0 1) +
        s / (s + t) * (t * g 1 0 + (1 - t) * g 1 1))) := by
  let r₀ := (1 - s) * g 0 0 + s * g 0 1
  let r₁ := t * g 1 0 + (1 - t) * g 1 1
  let m := t / (s + t) * r₀ + s / (s + t) * r₁
  let H (i : S) := if i = 0 then 0 else (r₁ - r₀) / (s + t)
  let d (i j : S) := g i j - m + (H j - H i)
  have mean (i : S) : ∑ j, environmentTransition s t i j * d i j = 0 := by
    fin_cases i <;> simp [Fin.sum_univ_two, environmentTransition, d, H, m, r₀, r₁] <;>
      field_simp <;> ring
  filter_upwards [centered_average hm step d mean] with ω hω
  obtain ⟨K, hK⟩ := Finite.exists_le fun q : S × S => |H q.1 - H q.2|
  have ends := bounded_div (fun n => hK (I n ω, I 0 ω))
  have main := (hω.add ((tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const m)).sub ends
  simp only [one_mul, zero_add, sub_zero] at main
  refine main.congr fun n => ?_
  simp only [d, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have telesc := sum_range_sub (fun k => H (I k ω)) n
  simp only [sum_sub_distrib] at telesc
  field_simp; linarith

private lemma factor {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (h : A.rank = 1)
    (nn : ∀ i j, 0 ≤ A i j) : ∃ u v : Fin p → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
      A = vecMulVec u v := by
  let C := Submodule.span ℝ (Set.range A.col)
  have hc : Module.finrank ℝ C ≤ 1 := by rw [← A.rank_eq_finrank_span_cols]; exact h.le
  obtain ⟨u, hu⟩ := finrank_le_one_iff.mp hc
  choose v hv using fun j => hu (⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩ : C)
  refine ⟨fun i => |u.val i|, fun j => |v j|, fun _ => abs_nonneg _, fun _ => abs_nonneg _, ?_⟩
  ext i j
  have eq := congrArg (fun z : C => z.val i) (hv j)
  change v j * u.val i = A i j at eq
  rw [vecMulVec_apply, ← abs_mul, mul_comm, eq, abs_of_nonneg (nn i j)]

private lemma outer_mul {p : ℕ} (u v w z : Fin p → ℝ) :
    vecMulVec u v * vecMulVec w z = (v ⬝ᵥ w) • vecMulVec u z := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]

private lemma product_factor {p : ℕ} (u v : S → Fin p → ℝ) (i : ℕ → S) (n : ℕ) :
    meanMatrixProduct (fun e => vecMulVec (u e) (v e)) i (n + 1) =
      (∏ k ∈ range n, (v (i (k + 1))) ⬝ᵥ (u (i (k + 2)))) •
        vecMulVec (u (i 1)) (v (i (n + 1))) := by
  induction n with
  | zero => simp [meanMatrixProduct]
  | succ n ih =>
    change (List.ofFn (fun k : Fin (n + 1 + 1) =>
      vecMulVec (u (i (k.val + 1))) (v (i (k.val + 1))))).prod = _
    rw [List.ofFn_succ', List.prod_concat]
    change meanMatrixProduct (fun e => vecMulVec (u e) (v e)) i (n + 1) * _ = _
    rw [ih, Matrix.smul_mul, outer_mul, smul_smul, prod_range_succ]
    rfl

private lemma log_limit {p : ℕ} (u v : S → Fin p → ℝ) (i : ℕ → S)
    (cross : ∀ e f, 0 < v e ⬝ᵥ u f) {L : ℝ}
    (avg : Tendsto (fun n => (∑ k ∈ range n, Real.log (v (i k) ⬝ᵥ u (i (k + 1)))) /
        ((n : ℝ) + 1)) atTop (𝓝 L)) :
    Tendsto (fun n => Real.log ‖meanMatrixProduct (fun e => vecMulVec (u e) (v e)) i n‖ / (n : ℝ))
      atTop (𝓝 L) := by
  let g (k : ℕ) := Real.log (v (i k) ⬝ᵥ u (i (k + 1)))
  have mat (e f : S) : vecMulVec (u e) (v f) ≠ 0 := by
    intro h
    have z := congrArg Matrix.trace h
    simp only [trace_vecMulVec, trace_zero] at z
    exact (cross f e).ne' ((dotProduct_comm _ _).trans z)
  have logp (n : ℕ) : Real.log ‖meanMatrixProduct (fun e => vecMulVec (u e) (v e)) i (n + 1)‖ =
      (∑ k ∈ range n, g k) + (g n - g 0 + Real.log ‖vecMulVec (u (i 1)) (v (i (n + 1)))‖) := by
    rw [product_factor, norm_smul, Real.log_mul (norm_ne_zero_iff.mpr (prod_ne_zero_iff.mpr
      (fun _ _ => (cross _ _).ne'))) (norm_ne_zero_iff.mpr (mat _ _)), Real.norm_eq_abs,
      Real.log_abs, Real.log_prod (fun _ _ => (cross _ _).ne')]
    have tel := sum_range_sub g n
    rw [sum_sub_distrib] at tel
    change (∑ k ∈ range n, g (k + 1)) + _ = _
    linarith
  obtain ⟨K, hK⟩ := Finite.exists_le fun q : S × S => |Real.log (v q.1 ⬝ᵥ u q.2) - g 0 +
    Real.log ‖vecMulVec (u (i 1)) (v q.2)‖|
  have hb := bounded_div (fun n => hK (i n, i (n + 1)))
  apply (tendsto_add_atTop_iff_nat 1).mp
  convert avg.add hb using 1
  · ext n; rw [logp]; push_cast; rw [add_div]
  · simp

/-- For a stationary two-state Markov environment with leaving probabilities
`s₁, s₂ ∈ (0, 1]` (the periodic alternating case `s₁ = s₂ = 1` included), nonnegative rank-one
mean offspring matrices of any size `p` with positive individual traces and positive
mixed-product trace have almost-sure Lyapunov exponent
(s₁+s₂)⁻¹[s₂ log t₁+s₁ log t₂+s₁s₂ log(t₁₂/(t₁t₂))], where in the paper's numbering
t₁=tr M(1), t₂=tr M(2), and t₁₂=tr(M(1)M(2)). The Markov law is specified by all finite-history
probabilities, including the stationary initial distribution. The environment coordinates are
measurable, and the matrix norm is the maximum absolute row sum. The product starts at
generation 1. For one type, the correction term vanishes and the exponent equals the expectation
of the logarithm of the scalar mean at time 0, identified with its trace.

Choose entrywise nonnegative outer factors in each state. The individual traces give positive
diagonal pairings. The mixed trace is the product of the two nonnegative cross pairings, so
its positivity makes each cross pairing positive as well. Thus their real logarithms exist.
The product of outer products is a product of consecutive pairings times one endpoint
outer product, whose log norm is uniformly bounded. For the binary environment, center the
log pairing by solving the two-state Poisson equation. The cylinder law makes the corrected
increments bounded martingale differences, so their averages vanish almost surely.

Source: J. Blath, F. Hermann and M. Slowik, "A branching process model for dormancy
and seed banks in randomly fluctuating environments", Journal of Mathematical Biology
(2021), article 17, Definition 2.3, Lemma 3.1 and Corollary 3.2,
https://doi.org/10.1007/s00285-021-01639-6. -/
public theorem rank_one_markov_lyapunov_exponent_general
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s₁ s₂ : ℝ) (hs₁ : 0 < s₁) (hs₁_le : s₁ ≤ 1)
    (hs₂ : 0 < s₂) (hs₂_le : s₂ ≤ 1)
    (I : ℕ → Ω → Fin 2) (hI_measurable : ∀ n, Measurable (I n))
    (hI_law : ∀ (n : ℕ) (i : ℕ → Fin 2),
      μ {ω | ∀ k ≤ n, I k ω = i k} =
        ENNReal.ofReal (environmentWeight s₁ s₂ (i 0) *
          ∏ k ∈ Finset.range n, environmentTransition s₁ s₂ (i k) (i (k + 1))))
    (p : ℕ) (M : Fin 2 → Matrix (Fin p) (Fin p) ℝ)
    (hM_nonnegative : ∀ e a b, 0 ≤ M e a b)
    (hM_rank : ∀ e, (M e).rank = 1)
    (hM_trace : ∀ e, 0 < Matrix.trace (M e))
    (hM_mixed_trace : 0 < Matrix.trace (M 0 * M 1)) :
    let correction := s₁ * s₂ / (s₁ + s₂) *
      Real.log (Matrix.trace (M 0 * M 1) /
        (Matrix.trace (M 0) * Matrix.trace (M 1)))
    let φ := s₂ / (s₁ + s₂) * Real.log (Matrix.trace (M 0)) +
      s₁ / (s₁ + s₂) * Real.log (Matrix.trace (M 1)) + correction
    (∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n => Real.log ‖meanMatrixProduct M (fun k => I k ω) n‖ / (n : ℝ))
      Filter.atTop (nhds φ)) ∧
    (p = 1 → correction = 0 ∧ φ = ∫ ω, Real.log (Matrix.trace (M (I 0 ω))) ∂μ) := by
  classical
  have ht (i j : S) : 0 ≤ environmentTransition s₁ s₂ i j := by
    fin_cases i <;> fin_cases j <;> simp [environmentTransition, hs₁.le, hs₂.le, hs₁_le, hs₂_le]
  have hw (i : S) : 0 ≤ environmentWeight s₁ s₂ i := by
    unfold environmentWeight; split_ifs <;> positivity
  have step := atom_step hw ht hI_law
  choose u v hu hv hM using fun e => factor (M e) (hM_rank e) (hM_nonnegative e)
  let d (e f : S) := v e ⬝ᵥ u f
  have hn (e f : S) : 0 ≤ d e f := sum_nonneg fun j _ => mul_nonneg (hv _ _) (hu _ _)
  have diag (e : S) : (M e).trace = d e e := by rw [hM, trace_vecMulVec, dotProduct_comm]
  have mixed : (M 0 * M 1).trace = d 0 1 * d 1 0 := by
    rw [hM, hM, outer_mul, trace_smul, trace_vecMulVec, dotProduct_comm (u 0) (v 1)]; rfl
  have pos (e f : S) : 0 < d e f := by
    have h := hM_mixed_trace
    rw [mixed] at h
    fin_cases e <;> fin_cases f
    · exact (diag 0) ▸ hM_trace 0
    · exact pos_of_mul_pos_left h (hn 1 0)
    · exact pos_of_mul_pos_right h (hn 0 1)
    · exact (diag 1) ▸ hM_trace 1
  let g (e f : S) := Real.log (d e f)
  dsimp only
  constructor
  · filter_upwards [edge_average hs₁ hs₂ hI_measurable step g] with ω havg
    have lim := log_limit u v (fun k => I k ω) pos havg
    have eqM : M = fun e => vecMulVec (u e) (v e) := funext hM
    rw [← eqM] at lim
    convert lim using 2
    rw [Real.log_div hM_mixed_trace.ne' (mul_pos (hM_trace _) (hM_trace _)).ne', mixed,
      Real.log_mul (pos 0 1).ne' (pos 1 0).ne', Real.log_mul (hM_trace _).ne' (hM_trace _).ne',
      diag 0, diag 1]
    dsimp only [g]; field_simp; ring
  · rintro rfl
    have sc : (M 0 * M 1).trace = (M 0).trace * (M 1).trace := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have cor : s₁ * s₂ / (s₁ + s₂) *
        Real.log ((M 0 * M 1).trace / ((M 0).trace * (M 1).trace)) = 0 := by
      rw [sc, div_self (mul_pos (hM_trace _) (hM_trace _)).ne', Real.log_one, mul_zero]
    refine ⟨cor, ?_⟩
    have marg (e : S) : (μ.map (I 0)).real {e} = environmentWeight s₁ s₂ e := by
      rw [measureReal_def, Measure.map_apply (hI_measurable 0) (measurableSet_singleton _)]
      have atom := hI_law 0 (fun _ => e)
      simp only [Nat.le_zero, forall_eq, prod_range_zero, mul_one] at atom
      change (μ {ω | I 0 ω = e}).toReal = _
      rw [atom, ENNReal.toReal_ofReal (hw _)]
    rw [cor, add_zero, ← integral_map (hI_measurable 0).aemeasurable
      (Measurable.of_discrete (f := fun e => Real.log (M e).trace)).aestronglyMeasurable,
      integral_fintype Integrable.of_finite, Fin.sum_univ_two, marg, marg]
    simp [environmentWeight, smul_eq_mul]


/-- For a stationary two-state Markov environment with leaving probabilities
`s₁, s₂ ∈ (0, 1]` and `s₁ * s₂ < 1`, nonnegative rank-one mean offspring matrices
with positive individual traces and positive mixed-product trace have almost-sure Lyapunov
exponent (s₁+s₂)⁻¹[s₂ log t₁+s₁ log t₂+s₁s₂ log(t₁₂/(t₁t₂))], where in the paper's numbering
t₁=tr M(1), t₂=tr M(2), and t₁₂=tr(M(1)M(2)). The Markov law is specified by all finite-history
probabilities, including the stationary initial distribution. There are `p > 0` types,
the environment coordinates are measurable, and the matrix norm is the maximum absolute
row sum. The product starts at generation 1. For one type, the correction term vanishes
and the exponent equals the expectation of the logarithm of the scalar mean at time 0,
identified with its trace.

The hypotheses `s₁ * s₂ < 1` and `0 < p` stay only to keep the original statement;
`rank_one_markov_lyapunov_exponent_general` holds without them.

Source: J. Blath, F. Hermann and M. Slowik, "A branching process model for dormancy
and seed banks in randomly fluctuating environments", Journal of Mathematical Biology
(2021), article 17, Definition 2.3, Lemma 3.1 and Corollary 3.2,
https://doi.org/10.1007/s00285-021-01639-6. -/
@[deprecated_arg hs₁s₂ _hs₁s₂ (since := "2026-12-14"),
  deprecated_arg hp _hp (since := "2026-12-14")]
public theorem rank_one_markov_lyapunov_exponent
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s₁ s₂ : ℝ) (hs₁ : 0 < s₁) (hs₁_le : s₁ ≤ 1)
    (hs₂ : 0 < s₂) (hs₂_le : s₂ ≤ 1) (_hs₁s₂ : s₁ * s₂ < 1)
    (I : ℕ → Ω → Fin 2) (hI_measurable : ∀ n, Measurable (I n))
    (hI_law : ∀ (n : ℕ) (i : ℕ → Fin 2),
      μ {ω | ∀ k ≤ n, I k ω = i k} =
        ENNReal.ofReal (environmentWeight s₁ s₂ (i 0) *
          ∏ k ∈ Finset.range n, environmentTransition s₁ s₂ (i k) (i (k + 1))))
    (p : ℕ) (_hp : 0 < p) (M : Fin 2 → Matrix (Fin p) (Fin p) ℝ)
    (hM_nonnegative : ∀ e a b, 0 ≤ M e a b)
    (hM_rank : ∀ e, (M e).rank = 1)
    (hM_trace : ∀ e, 0 < Matrix.trace (M e))
    (hM_mixed_trace : 0 < Matrix.trace (M 0 * M 1)) :
    let correction := s₁ * s₂ / (s₁ + s₂) *
      Real.log (Matrix.trace (M 0 * M 1) /
        (Matrix.trace (M 0) * Matrix.trace (M 1)))
    let φ := s₂ / (s₁ + s₂) * Real.log (Matrix.trace (M 0)) +
      s₁ / (s₁ + s₂) * Real.log (Matrix.trace (M 1)) + correction
    (∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n => Real.log ‖meanMatrixProduct M (fun k => I k ω) n‖ / (n : ℝ))
      Filter.atTop (nhds φ)) ∧
    (p = 1 → correction = 0 ∧ φ = ∫ ω, Real.log (Matrix.trace (M (I 0 ω))) ∂μ) :=
  rank_one_markov_lyapunov_exponent_general μ s₁ s₂ hs₁ hs₁_le hs₂ hs₂_le I hI_measurable hI_law
    p M hM_nonnegative hM_rank hM_trace hM_mixed_trace
end
end WantedExt.Biology.RankOneMarkovLyapunovWanted
