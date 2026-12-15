/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ChenSteinPoissonApproximationDefs
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Chen–Stein Poisson process approximation

In the dependent Bernoulli setting of Arratia, Goldstein and Gordon
(`ProbabilityTheory.ChenStein.BernoulliSetting`), the law of the whole process `(X_α)_{α ∈ I}` and
the law of independent Poisson variables `(Y_α)` of means `p_α` are within total variation
`2(2b₁ + 2b₂ + b₃)` of each other (their Theorem 2). The proof works for any countable index set
and allows means equal to `0`; `tvDist_process_le_of_countable` states that form.

The argument resamples the coordinates from their Poisson laws one at a time, without the Stein
equation. For a measurable set `A` of configurations and a finite set `J` of indices, setting the
coordinates outside `J` to `0` in the indicator of `A` moves its integral under either law by at
most `∑_{α ∉ J} p_α`. The coordinates in `J` are then resampled one at a time
(`MeasureTheory.lmarginal`); once all of them are, the integral is the one under the product of
the Poisson laws (`MeasureTheory.lintegral_infinitePi_of_piFinset`). For a function `h` with
values in `[0, 1]`, write `h_j` for `h` with the coordinate `α` set to `j`. Resampling the
coordinate `α` changes the mean of `h` by at most `p_α²`, which bounds the gap between the means
of a function with values in `[0, 1]` under the Poisson and the Bernoulli laws of mean `p_α`, plus
`|E[(p_α - X_α)(h_1 - h_0)]|`. Setting the coordinates in `B_α \ {α}` to `0` in `h_1 - h_0` makes
it measurable for `σ(X_β : β ∉ B_α)`, at a cost of at most
`2 ∑_{β ∈ B_α \ {α}} (E(X_α X_β) + p_α p_β)`, and leaves at most
`E |E(X_α - p_α | σ(X_β : β ∉ B_α))|`. Summing over `α ∈ J` and letting `J` grow gives
`|P(X ∈ A) - P(Y ∈ A)| ≤ 2b₁ + 2b₂ + b₃` for every measurable `A`, and a Hahn decomposition turns
this into the bound on `MeasureTheory.tvDist`.

## Main statements

* `tvDist_process_le`: Theorem 2 of the source, in the dependent Bernoulli setting.
* `tvDist_process_le_of_countable`: the same bound for a countable index set, which may be empty,
  and means that may be `0`.

## Implementation notes

The source deduces Theorem 2 from its bound for finitely many block sums, which it proves with a
Stein operator for each coordinate (Section 6); the argument here is a different, direct one.
The dependent Bernoulli setting provides no `Countable I` instance: the proof of
`tvDist_process_le` obtains one from the positive means with finite sum, as
`ProbabilityTheory.ChenStein.b₃'_le_b₃` does.

## References

* [R. Arratia, L. Goldstein and L. Gordon, *Two Moments Suffice for Poisson Approximations: The
  Chen-Stein Method* (§2, p. 10; Theorem 2, p. 11; §6, pp. 22–24)][arratia1989two]
-/

public section

namespace WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted

open MeasureTheory ProbabilityTheory
open ProbabilityTheory.ChenStein
open scoped ENNReal NNReal

/-- For `r ≥ 0` and `h : ℕ → [0, 1]`, the mean of `h` under the Poisson law of mean `r` differs by
at most `r²` from `(1 - r) h(0) + r h(1)`, its mean under the Bernoulli law of mean `r` when
`r ≤ 1`. -/
private theorem abs_integral_poissonMeasure_sub_le (r : ℝ≥0) (h : ℕ → ℝ) (h0 : ∀ n, 0 ≤ h n)
    (h1 : ∀ n, h n ≤ 1) :
    |∫ n, h n ∂poissonMeasure r - ((1 - r) * h 0 + r * h 1)| ≤ (r : ℝ) ^ 2 := by
  set w : ℕ → ℝ := fun n => Real.exp (-r) * r ^ n / n.factorial with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => by positivity
  have hsum : HasSum w 1 := hasSum_one_poissonMeasure r
  have hle : ∀ n, w n * h n ≤ w n := fun n => mul_le_of_le_one_right (hw0 n) (h1 n)
  have hs : Summable fun n => w n * h n :=
    hsum.summable.of_nonneg_of_le (fun n => mul_nonneg (hw0 n) (h0 n)) hle
  have hR0 : 0 ≤ ∑' i, w (i + 2) * h (i + 2) := tsum_nonneg fun i => mul_nonneg (hw0 _) (h0 _)
  have hR1 : ∑' i, w (i + 2) * h (i + 2) ≤ ∑' i, w (i + 2) :=
    ((summable_nat_add_iff 2).2 hs).tsum_le_tsum (fun i => hle _)
      ((summable_nat_add_iff 2).2 hsum.summable)
  have hT := hsum.summable.sum_add_tsum_nat_add 2
  rw [hsum.tsum_eq] at hT
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  rw [← hs.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hT ⊢
  have e0 : w 0 = Real.exp (-r) := by simp [hw]
  have e1 : w 1 = Real.exp (-r) * r := by simp [hw]
  rw [e0, e1] at hT ⊢
  have hexp : 1 - (r : ℝ) ≤ Real.exp (-r) := Real.one_sub_le_exp_neg r
  have hr : (0 : ℝ) ≤ r := r.2
  have k1 : 0 ≤ (Real.exp (-r) - 1 + r) * (1 - h 0) := mul_nonneg (by linarith) (by linarith [h1 0])
  have k2 : 0 ≤ (r : ℝ) * (1 - Real.exp (-r)) * h 1 :=
    mul_nonneg (mul_nonneg hr (by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hr)])) (h0 1)
  have k3 : 0 ≤ (Real.exp (-r) - 1 + r) * h 0 := mul_nonneg (by linarith) (h0 0)
  have k4 : 0 ≤ (r : ℝ) * (1 - Real.exp (-r)) * (1 - h 1) :=
    mul_nonneg (mul_nonneg hr (by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hr)]))
      (by linarith [h1 1])
  have k5 : 0 ≤ (r : ℝ) * (r - (1 - Real.exp (-r))) := mul_nonneg hr (by linarith)
  rw [abs_le]
  constructor <;> nlinarith

/-- **One resampling step, abstract form.** Let `ξ` be measurable with values in `{0, 1}`,
`0 ≤ r ≤ 1`, `h` jointly measurable with values in `[0, 1]`, `m ≤ mΩ` a sub-σ-algebra and `d` an
`m`-measurable function with `|d| ≤ 1`. Replacing `h ω (ξ ω)` by its mean `∫ h ω dPo(r)` changes
the expectation by at most `r² + E |E(ξ - r | m)| + E [|ξ - r| |h ω 0 - h ω 1 - d ω|]`. -/
private theorem eNorm_resample_sub_le_aux {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ) (ξ : Ω → ℕ) (hξ : Measurable ξ)
    (hξ1 : ∀ ω, ξ ω ≤ 1) (r : ℝ≥0) (hr1 : (r : ℝ) ≤ 1) (h : Ω → ℕ → ℝ)
    (hh : Measurable (Function.uncurry h)) (hh0 : ∀ ω j, 0 ≤ h ω j) (hh1 : ∀ ω j, h ω j ≤ 1)
    (d : Ω → ℝ) (hd : StronglyMeasurable[m] d) (hd1 : ∀ ω, |d ω| ≤ 1) :
    ‖∫ ω, (∫ j, h ω j ∂poissonMeasure r) ∂P - ∫ ω, h ω (ξ ω) ∂P‖ₑ ≤
      ENNReal.ofReal ((r : ℝ) ^ 2) + ∫⁻ ω, ‖P[fun ω => (ξ ω : ℝ) - r | m] ω‖ₑ ∂P +
        ∫⁻ ω, ‖(ξ ω : ℝ) - r‖ₑ * ‖h ω 0 - h ω 1 - d ω‖ₑ ∂P := by
  have hr0 : (0 : ℝ) ≤ r := r.2
  have hRG : Measurable fun ω => ∫ j, h ω j ∂poissonMeasure r :=
    (StronglyMeasurable.integral_prod_right hh.stronglyMeasurable).measurable
  have hRG1 : ∀ ω, ‖∫ j, h ω j ∂poissonMeasure r‖ ≤ 1 := fun ω => by
    refine (norm_integral_le_of_norm_le_const (μ := poissonMeasure r) (C := 1)
      (ae_of_all _ fun j => ?_)).trans (by simp)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hh0 ω j], hh1 ω j⟩
  have hhξ : Measurable fun ω => h ω (ξ ω) := hh.comp (measurable_id.prodMk hξ)
  have hξr : Measurable fun ω => (ξ ω : ℝ) - r :=
    ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp hξ).sub_const _
  have hξr1 : ∀ ω, |(ξ ω : ℝ) - r| ≤ 1 := fun ω => by
    have h01 : (ξ ω : ℝ) ≤ 1 := by exact_mod_cast hξ1 ω
    have h00 : (0 : ℝ) ≤ ξ ω := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have hdm : Measurable d := hd.measurable.mono hm le_rfl
  have hint_f0 : Integrable (fun ω => (ξ ω : ℝ) - r) P :=
    Integrable.of_bound hξr.aestronglyMeasurable 1 (ae_of_all _ fun ω => hξr1 ω)
  have hint_f0d : Integrable (fun ω => ((ξ ω : ℝ) - r) * d ω) P :=
    Integrable.of_bound (hξr.mul hdm).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [hξr1 ω, hd1 ω, abs_nonneg ((ξ ω : ℝ) - r), abs_nonneg (d ω)])
  have hint_RG : Integrable (fun ω => ∫ j, h ω j ∂poissonMeasure r) P :=
    Integrable.of_bound hRG.aestronglyMeasurable 1 (ae_of_all _ hRG1)
  have hint_hξ : Integrable (fun ω => h ω (ξ ω)) P :=
    Integrable.of_bound hhξ.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hh0 ω (ξ ω)], hh1 ω (ξ ω)⟩)
  have hint_rest : Integrable (fun ω => (∫ j, h ω j ∂poissonMeasure r) - h ω (ξ ω) -
      ((ξ ω : ℝ) - r) * d ω) P := (hint_RG.sub hint_hξ).sub hint_f0d
  have hsplit : ∫ ω, (∫ j, h ω j ∂poissonMeasure r) ∂P - ∫ ω, h ω (ξ ω) ∂P =
      ∫ ω, ((∫ j, h ω j ∂poissonMeasure r) - h ω (ξ ω) - ((ξ ω : ℝ) - r) * d ω) ∂P +
        ∫ ω, ((ξ ω : ℝ) - r) * d ω ∂P := by
    rw [← integral_sub hint_RG hint_hξ, ← integral_add hint_rest hint_f0d]
    congr 1
    ext ω
    ring
  -- The `m`-measurable part is controlled by the conditional mean of `ξ - r`.
  have hcond : ‖∫ ω, ((ξ ω : ℝ) - r) * d ω ∂P‖ₑ ≤
      ∫⁻ ω, ‖P[fun ω => (ξ ω : ℝ) - r | m] ω‖ₑ ∂P := by
    have hdf : Integrable (d * fun ω => (ξ ω : ℝ) - r) P := by
      refine hint_f0d.congr (ae_of_all _ fun ω => ?_)
      simp [mul_comm]
    have h1 : ∫ ω, ((ξ ω : ℝ) - r) * d ω ∂P =
        ∫ ω, (d * P[fun ω => (ξ ω : ℝ) - r | m]) ω ∂P := by
      calc ∫ ω, ((ξ ω : ℝ) - r) * d ω ∂P
          = ∫ ω, (d * fun ω => (ξ ω : ℝ) - r) ω ∂P := by
            congr 1; ext ω; simp [mul_comm]
        _ = ∫ ω, P[d * fun ω => (ξ ω : ℝ) - r | m] ω ∂P := (integral_condExp hm).symm
        _ = _ := integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hd hdf hint_f0)
    rw [h1]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω => ?_)
    rw [Pi.mul_apply, eNorm_mul]
    have : ‖d ω‖ₑ ≤ 1 := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_one.2 (hd1 ω)
    calc ‖d ω‖ₑ * ‖P[fun ω => (ξ ω : ℝ) - r | m] ω‖ₑ
        ≤ 1 * ‖P[fun ω => (ξ ω : ℝ) - r | m] ω‖ₑ := by gcongr
      _ = _ := one_mul _
  -- The rest is the Poisson–Bernoulli error plus the error made in replacing `h ω 0 - h ω 1`.
  have hrest : ‖∫ ω, ((∫ j, h ω j ∂poissonMeasure r) - h ω (ξ ω) -
      ((ξ ω : ℝ) - r) * d ω) ∂P‖ₑ ≤
      ENNReal.ofReal ((r : ℝ) ^ 2) + ∫⁻ ω, ‖(ξ ω : ℝ) - r‖ₑ * ‖h ω 0 - h ω 1 - d ω‖ₑ ∂P := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hpt : ∀ ω, ‖(∫ j, h ω j ∂poissonMeasure r) - h ω (ξ ω) - ((ξ ω : ℝ) - r) * d ω‖ₑ ≤
        ENNReal.ofReal ((r : ℝ) ^ 2) + ‖(ξ ω : ℝ) - r‖ₑ * ‖h ω 0 - h ω 1 - d ω‖ₑ := by
      intro ω
      have hhω : h ω (ξ ω) = (1 - (ξ ω : ℝ)) * h ω 0 + ξ ω * h ω 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hξ1 ω) with h0 | h0 <;> simp [h0]
      have heq : (∫ j, h ω j ∂poissonMeasure r) - h ω (ξ ω) - ((ξ ω : ℝ) - r) * d ω =
          ((∫ j, h ω j ∂poissonMeasure r) - ((1 - r) * h ω 0 + r * h ω 1)) +
            ((ξ ω : ℝ) - r) * (h ω 0 - h ω 1 - d ω) := by
        rw [hhω]; ring
      rw [heq]
      refine (eNorm_add_le _ _).trans (add_le_add ?_ (eNorm_mul _ _).le)
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal
        (abs_integral_poissonMeasure_sub_le r (h ω) (hh0 ω) (hh1 ω))
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rw [hsplit]
  refine (eNorm_add_le _ _).trans ?_
  calc _ ≤ (ENNReal.ofReal ((r : ℝ) ^ 2) +
        ∫⁻ ω, ‖(ξ ω : ℝ) - r‖ₑ * ‖h ω 0 - h ω 1 - d ω‖ₑ ∂P) +
        ∫⁻ ω, ‖P[fun ω => (ξ ω : ℝ) - r | m] ω‖ₑ ∂P := add_le_add hrest hcond
    _ = _ := by ring

private theorem pr_le_one {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : I → Ω → ℕ) (hle : ∀ a ω, X a ω ≤ 1) (a : I) :
    pr P X a ≤ 1 :=
  calc pr P X a = ∫⁻ ω, (X a ω : ℝ≥0∞) ∂P := rfl
    _ ≤ ∫⁻ _, 1 ∂P := lintegral_mono fun ω => by exact_mod_cast hle a ω
    _ = 1 := by simp

private theorem tsum_subtype_eq_add_tsum_diff {I : Type*} (s : Set I) {k : I} (hk : k ∈ s)
    (f : I → ℝ≥0∞) : ∑' b : s, f b = f k + ∑' b : (s \ {k} : Set I), f b := by
  have h := tsum_insert (f := f) (s := s \ {k}) (i := k) (by simp)
  rwa [Set.insert_sdiff_self_of_mem hk] at h

/-- **One resampling step.** Resampling the coordinate `k` of the process from `Po(p_k)` changes
the expectation of a measurable function with values in `[0, 1]` by at most
`E |E(X_k - p_k | σ(X_β : β ∉ B_k))| + 2 ∑_{β ∈ B_k \ {k}} E(X_k X_β) + 2 ∑_{β ∈ B_k} p_k p_β`. -/
private theorem eNorm_resample_sub_le {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    [DecidableEq I] (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → ℕ) (B : I → Set I)
    (hmeas : ∀ a, Measurable (X a)) (hle : ∀ a ω, X a ω ≤ 1) (hmem : ∀ a, a ∈ B a)
    (G : (I → ℕ) → ℝ) (hG : Measurable G) (hG0 : ∀ z, 0 ≤ G z) (hG1 : ∀ z, G z ≤ 1) (k : I) :
    ‖∫ ω, (∫ j, G (Function.update (fun a => X a ω) k j)
          ∂poissonMeasure (pr P X k).toNNReal) ∂P - ∫ ω, G (fun a => X a ω) ∂P‖ₑ ≤
      ∫⁻ ω, ‖P[fun ω => (X k ω : ℝ) - (pr P X k).toReal | outsideSigma X B k] ω‖ₑ ∂P +
        2 * ∑' b : (B k \ {k} : Set I), ∫⁻ ω, (X k ω * X b ω : ℝ≥0∞) ∂P +
        2 * ∑' b : B k, pr P X k * pr P X b := by
  classical
  have hpr1 : pr P X k ≤ 1 := pr_le_one P X hle k
  have hprt : pr P X k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hpr1
  have hr : ((pr P X k).toNNReal : ℝ) = (pr P X k).toReal := ENNReal.coe_toNNReal_eq_toReal _
  have hp0 : (0 : ℝ) ≤ (pr P X k).toReal := ENNReal.toReal_nonneg
  have hr1 : ((pr P X k).toNNReal : ℝ) ≤ 1 := by
    rw [hr]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hpr1)
  have hm : outsideSigma X B k ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun b _ => (hmeas b).comap_le
  have hx : Measurable fun ω (a : I) => X a ω := Measurable.of_eval hmeas
  have hy : Measurable[outsideSigma X B k] fun ω (a : I) => if a ∈ B k then 0 else X a ω := by
    refine @Measurable.of_eval _ _ _ (outsideSigma X B k) _ _ fun a => ?_
    by_cases ha : a ∈ B k
    · simp only [ha, ↓reduceIte]; exact measurable_const
    · simp only [ha, ↓reduceIte]
      exact .of_comap_le <| le_iSup_of_le a (le_iSup_of_le ha le_rfl)
  have huncurry : Measurable (Function.uncurry fun ω (j : ℕ) =>
      G (Function.update (fun a => X a ω) k j)) :=
    hG.comp (measurable_update'.comp ((hx.comp measurable_fst).prodMk measurable_snd))
  have hd : StronglyMeasurable[outsideSigma X B k] fun ω =>
      G (Function.update (fun a => if a ∈ B k then 0 else X a ω) k 0) -
        G (Function.update (fun a => if a ∈ B k then 0 else X a ω) k 1) :=
    ((hG.comp (measurable_update_left.comp hy)).sub
      (hG.comp (measurable_update_left.comp hy))).stronglyMeasurable
  have key := eNorm_resample_sub_le_aux P hm (X k) (hmeas k) (hle k)
    (pr P X k).toNNReal hr1 (fun ω j => G (Function.update (fun a => X a ω) k j)) huncurry
    (fun ω j => hG0 _) (fun ω j => hG1 _) _ hd (fun ω => by
      rw [abs_le]
      constructor <;>
        linarith [hG0 (Function.update (fun a => if a ∈ B k then 0 else X a ω) k 0),
          hG1 (Function.update (fun a => if a ∈ B k then 0 else X a ω) k 0),
          hG0 (Function.update (fun a => if a ∈ B k then 0 else X a ω) k 1),
          hG1 (Function.update (fun a => if a ∈ B k then 0 else X a ω) k 1)])
  simp only [Function.update_eq_self, hr] at key
  refine key.trans ?_
  -- Setting the coordinates in `B_k \ {k}` to `0` changes `h(1) - h(0)` only when one of them
  -- is nonzero.
  have hpt : ∀ ω, ‖(X k ω : ℝ) - (pr P X k).toReal‖ₑ *
      ‖G (Function.update (fun a => X a ω) k 0) - G (Function.update (fun a => X a ω) k 1) -
        (G (Function.update (fun a => if a ∈ B k then 0 else X a ω) k 0) -
          G (Function.update (fun a => if a ∈ B k then 0 else X a ω) k 1))‖ₑ ≤
      ((X k ω : ℝ≥0∞) + pr P X k) * (2 * ∑' b : (B k \ {k} : Set I), (X b ω : ℝ≥0∞)) := by
    intro ω
    refine mul_le_mul' ?_ ?_
    · rw [Real.eNorm_eq_ofReal_abs]
      calc ENNReal.ofReal |(X k ω : ℝ) - (pr P X k).toReal|
          ≤ ENNReal.ofReal ((X k ω : ℝ) + (pr P X k).toReal) := by
            refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
            rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hp0]
        _ = (X k ω : ℝ≥0∞) + pr P X k := by
            rw [ENNReal.ofReal_add (Nat.cast_nonneg _) hp0, ENNReal.ofReal_natCast,
              ENNReal.ofReal_toReal hprt]
    · by_cases hall : ∀ b ∈ B k \ {k}, X b ω = 0
      · have heq : ∀ j, Function.update (fun a => X a ω) k j =
            Function.update (fun a => if a ∈ B k then 0 else X a ω) k j := by
          intro j
          funext a
          by_cases hak : a = k
          · subst hak; simp
          · simp only [Function.update_of_ne hak]
            split_ifs with ha
            · exact hall a ⟨ha, hak⟩
            · rfl
        rw [heq 0, heq 1, sub_self, eNorm_zero]
        exact zero_le
      · push Not at hall
        obtain ⟨b, hb, hb0⟩ := hall
        have h1 : (1 : ℝ≥0∞) ≤ ∑' b : (B k \ {k} : Set I), (X b ω : ℝ≥0∞) :=
          le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hb0)
            (le_tsum (fun b : (B k \ {k} : Set I) => (X b ω : ℝ≥0∞)) ⟨b, hb⟩)
        have h2 : ‖G (Function.update (fun a => X a ω) k 0) -
            G (Function.update (fun a => X a ω) k 1) -
            (G (Function.update (fun a => if a ∈ B k then 0 else X a ω) k 0) -
              G (Function.update (fun a => if a ∈ B k then 0 else X a ω) k 1))‖ₑ ≤ 2 := by
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 2]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_le]
          constructor <;>
            linarith [hG0 (Function.update (fun a => if a ∈ B k then 0 else X a ω) k 0),
              hG1 (Function.update (fun a => if a ∈ B k then 0 else X a ω) k 0),
              hG0 (Function.update (fun a => if a ∈ B k then 0 else X a ω) k 1),
              hG1 (Function.update (fun a => if a ∈ B k then 0 else X a ω) k 1),
              hG0 (Function.update (fun a => X a ω) k 0),
              hG1 (Function.update (fun a => X a ω) k 0),
              hG0 (Function.update (fun a => X a ω) k 1),
              hG1 (Function.update (fun a => X a ω) k 1)]
        calc _ ≤ (2 : ℝ≥0∞) := h2
          _ = 2 * 1 := (mul_one 2).symm
          _ ≤ _ := by gcongr
  have hXm : ∀ a, Measurable fun ω => (X a ω : ℝ≥0∞) := fun a =>
    (measurable_from_nat (f := fun n : ℕ => (n : ℝ≥0∞))).comp (hmeas a)
  have hint : ∫⁻ ω, ((X k ω : ℝ≥0∞) + pr P X k) *
      (2 * ∑' b : (B k \ {k} : Set I), (X b ω : ℝ≥0∞)) ∂P =
      2 * (∑' b : (B k \ {k} : Set I), ∫⁻ ω, (X k ω * X b ω : ℝ≥0∞) ∂P +
        ∑' b : (B k \ {k} : Set I), pr P X k * pr P X b) := by
    have hpt' : ∀ ω, ((X k ω : ℝ≥0∞) + pr P X k) *
        (2 * ∑' b : (B k \ {k} : Set I), (X b ω : ℝ≥0∞)) =
        2 * ∑' b : (B k \ {k} : Set I), ((X k ω : ℝ≥0∞) * X b ω + pr P X k * X b ω) := by
      intro ω
      rw [mul_left_comm, ← ENNReal.tsum_mul_left]
      congr 1
      congr 1
      ext b
      ring
    simp_rw [hpt']
    have hterm : ∀ b : (B k \ {k} : Set I), Measurable fun ω =>
        (X k ω : ℝ≥0∞) * X b ω + pr P X k * X b ω := fun b =>
      ((hXm k).mul (hXm b)).add ((hXm b).const_mul _)
    rw [lintegral_const_mul _ (Measurable.tsum hterm),
      lintegral_tsum fun b => (hterm b).aemeasurable]
    congr 1
    rw [← tsum_add]
    congr 1
    ext b
    have hmul : Measurable fun ω => (X k ω : ℝ≥0∞) * X b ω := (hXm k).mul (hXm b)
    rw [lintegral_add_left hmul, lintegral_const_mul _ (hXm b)]
    rfl
  refine (add_le_add_right (lintegral_mono hpt) _).trans ?_
  rw [hint, tsum_subtype_eq_add_tsum_diff (B k) (hmem k) (fun b => pr P X k * pr P X b),
    ENNReal.ofReal_pow hp0, ENNReal.ofReal_toReal hprt]
  calc _ = ∫⁻ ω, ‖P[fun ω => (X k ω : ℝ) - (pr P X k).toReal | outsideSigma X B k] ω‖ₑ ∂P +
        2 * ∑' b : (B k \ {k} : Set I), ∫⁻ ω, (X k ω * X b ω : ℝ≥0∞) ∂P +
        2 * ∑' b : (B k \ {k} : Set I), pr P X k * pr P X b + pr P X k * pr P X k := by ring
    _ ≤ ∫⁻ ω, ‖P[fun ω => (X k ω : ℝ) - (pr P X k).toReal | outsideSigma X B k] ω‖ₑ ∂P +
        2 * ∑' b : (B k \ {k} : Set I), ∫⁻ ω, (X k ω * X b ω : ℝ≥0∞) ∂P +
        2 * ∑' b : (B k \ {k} : Set I), pr P X k * pr P X b +
          2 * (pr P X k * pr P X k) :=
      add_le_add le_rfl (le_mul_of_one_le_left zero_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    _ = _ := by ring

/-- The cost of resampling the coordinate `k`: the summand of `b₃ + 2 b₂ + 2 b₁` at `k`. -/
private noncomputable def stepCost {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : I → Ω → ℕ) (B : I → Set I) (k : I) : ℝ≥0∞ :=
  ∫⁻ ω, ‖P[fun ω => (X k ω : ℝ) - (pr P X k).toReal | outsideSigma X B k] ω‖ₑ ∂P +
    2 * ∑' b : (B k \ {k} : Set I), ∫⁻ ω, (X k ω * X b ω : ℝ≥0∞) ∂P +
    2 * ∑' b : B k, pr P X k * pr P X b

private theorem tsum_stepCost {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : I → Ω → ℕ) (B : I → Set I) :
    ∑' k, stepCost P X B k = b₃ P X B + 2 * b₂ P X B + 2 * b₁ P X B := by
  simp only [stepCost, b₁, b₂, b₃, tsum_add, ENNReal.tsum_mul_left]

private theorem ofReal_le_ofReal_add_eNorm_sub {a b : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal a ≤ ENNReal.ofReal b + ‖a - b‖ₑ := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add hb (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (a - b)])

/-- One resampling step for a function with values in `[0, 1]`, as two inequalities in
`ℝ≥0∞`. -/
private theorem lintegral_resample_le {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    [DecidableEq I] (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → ℕ) (B : I → Set I)
    (hmeas : ∀ a, Measurable (X a)) (hle : ∀ a ω, X a ω ≤ 1) (hmem : ∀ a, a ∈ B a)
    (g : (I → ℕ) → ℝ≥0∞) (hg : Measurable g) (hg1 : ∀ z, g z ≤ 1) (k : I) :
    (∫⁻ ω, ∫⁻ j, g (Function.update (fun a => X a ω) k j)
        ∂poissonMeasure (pr P X k).toNNReal ∂P ≤
      ∫⁻ ω, g (fun a => X a ω) ∂P + stepCost P X B k) ∧
    (∫⁻ ω, g (fun a => X a ω) ∂P ≤
      ∫⁻ ω, ∫⁻ j, g (Function.update (fun a => X a ω) k j)
        ∂poissonMeasure (pr P X k).toNNReal ∂P + stepCost P X B k) := by
  have hx : Measurable fun ω (a : I) => X a ω := Measurable.of_eval hmeas
  have hG0 : ∀ z, 0 ≤ (g z).toReal := fun z => ENNReal.toReal_nonneg
  have hG1 : ∀ z, (g z).toReal ≤ 1 := fun z =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg1 z)
  have key := eNorm_resample_sub_le P X B hmeas hle hmem (fun z => (g z).toReal) hg.ennreal_toReal
    hG0 hG1 k
  have hF : Measurable fun ω => ∫⁻ j, g (Function.update (fun a => X a ω) k j)
      ∂poissonMeasure (pr P X k).toNNReal :=
    Measurable.lintegral_prod_right'
      (hg.comp (measurable_update'.comp ((hx.comp measurable_fst).prodMk measurable_snd)))
  have hF1 : ∀ ω, ∫⁻ j, g (Function.update (fun a => X a ω) k j)
      ∂poissonMeasure (pr P X k).toNNReal ≤ 1 := fun ω =>
    (lintegral_mono fun j => hg1 _).trans (by simp)
  have hgx : Measurable fun ω => g (fun a => X a ω) := hg.comp hx
  have e0 : ∫⁻ ω, g (fun a => X a ω) ∂P =
      ENNReal.ofReal (∫ ω, (g (fun a => X a ω)).toReal ∂P) := by
    rw [integral_toReal hgx.aemeasurable
      (ae_of_all _ fun ω => (hg1 _).trans_lt ENNReal.one_lt_top), ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun ω => hg1 _).trans (by simp))
  have hinner : ∀ ω, (∫⁻ j, g (Function.update (fun a => X a ω) k j)
      ∂poissonMeasure (pr P X k).toNNReal).toReal =
      ∫ j, (g (Function.update (fun a => X a ω) k j)).toReal
        ∂poissonMeasure (pr P X k).toNNReal := fun ω =>
    (integral_toReal measurable_from_nat.aemeasurable
      (ae_of_all _ fun j => (hg1 _).trans_lt ENNReal.one_lt_top)).symm
  have e1 : ∫⁻ ω, ∫⁻ j, g (Function.update (fun a => X a ω) k j)
      ∂poissonMeasure (pr P X k).toNNReal ∂P =
      ENNReal.ofReal (∫ ω, (∫ j, (g (Function.update (fun a => X a ω) k j)).toReal
        ∂poissonMeasure (pr P X k).toNNReal) ∂P) := by
    simp_rw [← hinner]
    rw [integral_toReal hF.aemeasurable
      (ae_of_all _ fun ω => (hF1 ω).trans_lt ENNReal.one_lt_top), ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono hF1).trans (by simp))
  rw [e0, e1]
  have hnn0 : 0 ≤ ∫ ω, (g (fun a => X a ω)).toReal ∂P := integral_nonneg fun ω => hG0 _
  have hnn1 : 0 ≤ ∫ ω, (∫ j, (g (Function.update (fun a => X a ω) k j)).toReal
      ∂poissonMeasure (pr P X k).toNNReal) ∂P :=
    integral_nonneg fun ω => integral_nonneg fun j => hG0 _
  constructor
  · exact (ofReal_le_ofReal_add_eNorm_sub hnn0).trans (add_le_add le_rfl key)
  · refine (ofReal_le_ofReal_add_eNorm_sub hnn1).trans (add_le_add le_rfl ?_)
    rw [← eNorm_neg, neg_sub]
    exact key

/-- Resampling the coordinates in a finite set `S`, one at a time: the expectation of a
function with values in `[0, 1]` moves by at most `∑_{k ∈ S}` of the step costs. -/
private theorem lintegral_lmarginal_le {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    [DecidableEq I] (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → ℕ) (B : I → Set I)
    (hmeas : ∀ a, Measurable (X a)) (hle : ∀ a ω, X a ω ≤ 1) (hmem : ∀ a, a ∈ B a)
    (f : (I → ℕ) → ℝ≥0∞) (hf : Measurable f) (hf1 : ∀ z, f z ≤ 1) (S : Finset I) :
    (∫⁻ ω, f (fun a => X a ω) ∂P ≤
      ∫⁻ ω, (∫⋯∫⁻_S, f ∂fun a => poissonMeasure (pr P X a).toNNReal) (fun a => X a ω) ∂P +
        ∑ k ∈ S, stepCost P X B k) ∧
    (∫⁻ ω, (∫⋯∫⁻_S, f ∂fun a => poissonMeasure (pr P X a).toNNReal) (fun a => X a ω) ∂P ≤
      ∫⁻ ω, f (fun a => X a ω) ∂P + ∑ k ∈ S, stepCost P X B k) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    have hg : Measurable (∫⋯∫⁻_S, f ∂fun a => poissonMeasure (pr P X a).toNNReal) :=
      hf.lmarginal _
    have hg1 : ∀ z, (∫⋯∫⁻_S, f ∂fun a => poissonMeasure (pr P X a).toNNReal) z ≤ 1 := fun z =>
      (lintegral_mono fun y => hf1 _).trans (by simp)
    have hins : ∀ z, (∫⋯∫⁻_insert k S, f ∂fun a => poissonMeasure (pr P X a).toNNReal) z =
        ∫⁻ j, (∫⋯∫⁻_S, f ∂fun a => poissonMeasure (pr P X a).toNNReal) (Function.update z k j)
          ∂poissonMeasure (pr P X k).toNNReal :=
      fun z => lmarginal_insert f hf hk z
    obtain ⟨h1, h2⟩ := lintegral_resample_le P X B hmeas hle hmem _ hg hg1 k
    simp_rw [hins]
    rw [Finset.sum_insert hk]
    constructor
    · calc _ ≤ _ := ih.1
        _ ≤ _ := add_le_add h2 le_rfl
        _ = _ := by ring
    · calc _ ≤ _ := h1
        _ ≤ _ := add_le_add ih.2 le_rfl
        _ = _ := by ring

/-- Set the coordinates outside `J` to `0`. -/
private def trunc {I : Type*} [DecidableEq I] (J : Finset I) (z : I → ℕ) : I → ℕ :=
  fun a => if a ∈ J then z a else 0

private theorem measurable_trunc {I : Type*} [DecidableEq I] (J : Finset I) :
    Measurable[Filtration.piFinset J] (trunc J) := by
  refine @Measurable.of_eval _ _ _ (Filtration.piFinset J) _ _ fun a => ?_
  by_cases ha : a ∈ J
  · simp only [trunc, ha, ↓reduceIte]
    exact (measurable_pi_apply (⟨a, ha⟩ : J)).comp (comap_measurable J.restrict)
  · simp only [trunc, ha, ↓reduceIte]
    exact measurable_const

private theorem measurableSet_ne_zero {I : Type*} (a : I) :
    MeasurableSet {w : I → ℕ | w a ≠ 0} :=
  (measurableSet_singleton 0).compl.preimage (measurable_pi_apply (X := fun _ : I => ℕ) a)

private theorem indicator_le_trunc {I : Type*} [DecidableEq I] (A : Set (I → ℕ))
    (J : Finset I) (z : I → ℕ) :
    A.indicator (1 : (I → ℕ) → ℝ≥0∞) z ≤ A.indicator 1 (trunc J z) +
        ∑' a : {a // a ∉ J}, {w : I → ℕ | w a ≠ 0}.indicator 1 z ∧
      A.indicator (1 : (I → ℕ) → ℝ≥0∞) (trunc J z) ≤ A.indicator 1 z +
        ∑' a : {a // a ∉ J}, {w : I → ℕ | w a ≠ 0}.indicator 1 z := by
  by_cases h : ∀ a ∉ J, z a = 0
  · have : trunc J z = z := by
      funext a
      by_cases ha : a ∈ J
      · simp [trunc, ha]
      · simp [trunc, ha, h a ha]
    rw [this]
    exact ⟨le_self_add, le_self_add⟩
  · push Not at h
    obtain ⟨a, ha, hza⟩ := h
    have h1 : (1 : ℝ≥0∞) ≤ ∑' a : {a // a ∉ J}, {w : I → ℕ | w a ≠ 0}.indicator 1 z :=
      le_trans (by simp [hza])
        (le_tsum (fun a : {a // a ∉ J} => {w : I → ℕ | w a ≠ 0}.indicator
          (1 : (I → ℕ) → ℝ≥0∞) z) ⟨a, ha⟩)
    have hA : ∀ w, A.indicator (1 : (I → ℕ) → ℝ≥0∞) w ≤ 1 := fun w =>
      Set.indicator_le_self' (fun _ _ => zero_le_one) w
    exact ⟨(hA _).trans (h1.trans le_add_self), (hA _).trans (h1.trans le_add_self)⟩

/-- Setting the coordinates outside `J` to `0` moves the measure of a set by at most the mass
of the configurations with a nonzero coordinate outside `J`. -/
private theorem measure_le_trunc {I : Type*} [Countable I] [DecidableEq I]
    (ν : Measure (I → ℕ)) {A : Set (I → ℕ)} (hA : MeasurableSet A) (J : Finset I) :
    ν A ≤ ∫⁻ z, A.indicator 1 (trunc J z) ∂ν + ∑' a : {a // a ∉ J}, ν {w | w a ≠ 0} ∧
      ∫⁻ z, A.indicator 1 (trunc J z) ∂ν ≤ ν A + ∑' a : {a // a ∉ J}, ν {w | w a ≠ 0} := by
  have hmeas : ∀ a : {a // a ∉ J}, Measurable ({w : I → ℕ | w (a : I) ≠ 0}.indicator
      (1 : (I → ℕ) → ℝ≥0∞)) := fun a => measurable_one.indicator (measurableSet_ne_zero _)
  have htsum : ∫⁻ z, ∑' a : {a // a ∉ J}, {w : I → ℕ | w a ≠ 0}.indicator 1 z ∂ν =
      ∑' a : {a // a ∉ J}, ν {w | w a ≠ 0} := by
    rw [lintegral_tsum fun a => (hmeas a).aemeasurable]
    congr 1
    ext a
    exact lintegral_indicator_one (measurableSet_ne_zero _)
  rw [← lintegral_indicator_one hA, ← htsum]
  constructor
  · rw [← lintegral_add_right _ (Measurable.tsum hmeas)]
    exact lintegral_mono fun z => (indicator_le_trunc A J z).1
  · rw [← lintegral_add_right _ (Measurable.tsum hmeas)]
    exact lintegral_mono fun z => (indicator_le_trunc A J z).2

private theorem map_ne_zero_le {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : I → Ω → ℕ) (hmeas : ∀ a, Measurable (X a)) (a : I) :
    (P.map fun ω a => X a ω) {w | w a ≠ 0} ≤ pr P X a := by
  rw [Measure.map_apply (Measurable.of_eval hmeas) (measurableSet_ne_zero a)]
  calc P ((fun ω a => X a ω) ⁻¹' {w | w a ≠ 0})
      = ∫⁻ ω, ((fun ω a => X a ω) ⁻¹' {w : I → ℕ | w a ≠ 0}).indicator 1 ω ∂P :=
        (lintegral_indicator_one
          ((measurableSet_ne_zero a).preimage (Measurable.of_eval hmeas))).symm
    _ ≤ ∫⁻ ω, (X a ω : ℝ≥0∞) ∂P := lintegral_mono fun ω => by
        by_cases h : X a ω = 0
        · simp [h]
        · rw [Set.indicator_of_mem
            (show ω ∈ (fun ω a => X a ω) ⁻¹' {w : I → ℕ | w a ≠ 0} from h), Pi.one_apply]
          exact_mod_cast Nat.one_le_iff_ne_zero.2 h

private theorem infinitePi_ne_zero_le {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : I → Ω → ℕ) (hle : ∀ a ω, X a ω ≤ 1) (a : I) :
    (Measure.infinitePi fun a => poissonMeasure (pr P X a).toNNReal) {w | w a ≠ 0} ≤
      pr P X a := by
  have hprt : pr P X a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (pr_le_one P X hle a)
  have hset : {w : I → ℕ | w a ≠ 0} = (fun w => w a) ⁻¹' {0}ᶜ := rfl
  rw [hset, ← Measure.map_apply (measurable_pi_apply a) (measurableSet_singleton 0).compl,
    Measure.infinitePi_map_eval, prob_compl_eq_one_sub (measurableSet_singleton 0),
    poissonMeasure_singleton, tsub_le_iff_right, ENNReal.coe_toNNReal_eq_toReal]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((pr P X a).toReal + Real.exp (-(pr P X a).toReal)) :=
        ENNReal.one_le_ofReal.2 (by linarith [Real.one_sub_le_exp_neg (pr P X a).toReal])
    _ = pr P X a + ENNReal.ofReal (Real.exp (-(pr P X a).toReal)) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hprt]

section Main

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- **Poisson process approximation for countably many indicators.** Let `I` be countable, `P` a
probability measure and `X_α`, `α ∈ I`, measurable with values in `{0, 1}`, whose means
`p_α = E X_α` (`ProbabilityTheory.ChenStein.pr`) have a finite sum `λ = ∑_α p_α`, and let
`α ∈ B_α ⊆ I` for every `α`. Then the law of the process `(X_α)_{α ∈ I}` and the law of independent
Poisson variables `(Y_α)` of means `p_α` satisfy `‖L(X) - L(Y)‖ ≤ 2(2b₁ + 2b₂ + b₃)`, where
`‖μ - ν‖` is Mathlib's total variation distance `MeasureTheory.tvDist`, which takes values in
`[0, 2]` on probability measures, and the coefficients `b₁`, `b₂`, `b₃` lie in `[0, ∞]`. Unlike
the dependent Bernoulli setting, `I` may be empty and some means may be `0`.

Source: [R. Arratia, L. Goldstein and L. Gordon, *Two Moments Suffice for Poisson Approximations:
The Chen-Stein Method* (Theorem 2, p. 11)][arratia1989two], for positive means and `λ > 0`; the
extension to an empty `I` and to means equal to `0` is derived here. -/
public theorem tvDist_process_le_of_countable [Countable I] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : I → Ω → ℕ) (B : I → Set I) (hmeas : ∀ a, Measurable (X a))
    (hle : ∀ a ω, X a ω ≤ 1) (hsum : ∑' a, pr P X a ≠ ⊤) (hmem : ∀ a, a ∈ B a) :
    ENNReal.ofReal (tvDist (P.map fun ω a => X a ω)
        (Measure.infinitePi fun a => poissonMeasure (pr P X a).toNNReal)) ≤
      2 * (2 * b₁ P X B + 2 * b₂ P X B + b₃ P X B) := by
  classical
  have hx : Measurable fun ω (a : I) => X a ω := Measurable.of_eval hmeas
  have : IsProbabilityMeasure (P.map fun ω a => X a ω) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2 inferInstance
  -- For a measurable set `A` and a finite set `J` of coordinates.
  have hJ : ∀ A, MeasurableSet A → ∀ J : Finset I,
      (P.map fun ω a => X a ω) A ≤
          (Measure.infinitePi fun a => poissonMeasure (pr P X a).toNNReal) A +
            ∑' k, stepCost P X B k + 2 * ∑' a : {a // a ∉ J}, pr P X a ∧
        (Measure.infinitePi fun a => poissonMeasure (pr P X a).toNNReal) A ≤
          (P.map fun ω a => X a ω) A + ∑' k, stepCost P X B k +
            2 * ∑' a : {a // a ∉ J}, pr P X a := by
    intro A hA J
    have hFm : Measurable[Filtration.piFinset J] fun z =>
        A.indicator (1 : (I → ℕ) → ℝ≥0∞) (trunc J z) :=
      (measurable_one.indicator hA).comp (measurable_trunc J)
    have hFm' : Measurable fun z => A.indicator (1 : (I → ℕ) → ℝ≥0∞) (trunc J z) :=
      hFm.mono ((Filtration.piFinset (X := fun _ : I => ℕ)).le J) le_rfl
    have hF1 : ∀ z, A.indicator (1 : (I → ℕ) → ℝ≥0∞) (trunc J z) ≤ 1 := fun z =>
      Set.indicator_le_self' (fun _ _ => zero_le_one) _
    obtain ⟨hμ1, hμ2⟩ := measure_le_trunc (P.map fun ω a => X a ω) hA J
    obtain ⟨hQ1, hQ2⟩ :=
      measure_le_trunc (Measure.infinitePi fun a => poissonMeasure (pr P X a).toNNReal) hA J
    have hTμ : ∑' a : {a // a ∉ J}, (P.map fun ω a => X a ω) {w | w a ≠ 0} ≤
        ∑' a : {a // a ∉ J}, pr P X a :=
      tsum_le_tsum fun a => map_ne_zero_le P X hmeas a
    have hTQ : ∑' a : {a // a ∉ J},
        (Measure.infinitePi fun a => poissonMeasure (pr P X a).toNNReal) {w | w a ≠ 0} ≤
        ∑' a : {a // a ∉ J}, pr P X a :=
      tsum_le_tsum fun a => infinitePi_ne_zero_le P X hle a
    obtain ⟨ht1, ht2⟩ := lintegral_lmarginal_le P X B hmeas hle hmem _ hFm' hF1 J
    have hmarg : ∀ z, (∫⋯∫⁻_J, (fun z => A.indicator (1 : (I → ℕ) → ℝ≥0∞) (trunc J z))
        ∂fun a => poissonMeasure (pr P X a).toNNReal) z =
        ∫⁻ w, A.indicator 1 (trunc J w)
          ∂Measure.infinitePi fun a => poissonMeasure (pr P X a).toNNReal := fun z =>
      (lintegral_infinitePi_of_piFinset _ hFm z).symm
    simp_rw [hmarg] at ht1 ht2
    rw [lintegral_const, measure_univ, mul_one] at ht1 ht2
    have hFμ : ∫⁻ z, A.indicator 1 (trunc J z) ∂(P.map fun ω a => X a ω) =
        ∫⁻ ω, A.indicator 1 (trunc J fun a => X a ω) ∂P := lintegral_map hFm' hx
    have hJsum : ∑ k ∈ J, stepCost P X B k ≤ ∑' k, stepCost P X B k := sum_le_tsum J
    rw [hFμ] at hμ1 hμ2
    constructor
    · calc _ ≤ _ := hμ1
        _ ≤ _ := add_le_add ht1 hTμ
        _ ≤ ((Measure.infinitePi fun a => poissonMeasure (pr P X a).toNNReal) A +
              ∑' a : {a // a ∉ J}, pr P X a + ∑' k, stepCost P X B k) +
            ∑' a : {a // a ∉ J}, pr P X a :=
          add_le_add (add_le_add (hQ2.trans (add_le_add le_rfl hTQ)) hJsum) le_rfl
        _ = _ := by ring
    · calc _ ≤ _ := hQ1
        _ ≤ _ := add_le_add ht2 hTQ
        _ ≤ ((P.map fun ω a => X a ω) A + ∑' a : {a // a ∉ J}, pr P X a +
              ∑' k, stepCost P X B k) + ∑' a : {a // a ∉ J}, pr P X a :=
          add_le_add (add_le_add (hμ2.trans (add_le_add le_rfl hTμ)) hJsum) le_rfl
        _ = _ := by ring
  -- Let `J` grow: the mass outside `J` tends to `0`.
  have hlim : Filter.Tendsto (fun J : Finset I => 2 * ∑' a : {a // a ∉ J}, pr P X a)
      Filter.atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_tsum_compl_atTop_zero (f := pr P X) hsum)
      (Or.inr ENNReal.ofNat_ne_top)
  have hbound : ∀ A, MeasurableSet A →
      (P.map fun ω a => X a ω) A ≤
          (Measure.infinitePi fun a => poissonMeasure (pr P X a).toNNReal) A +
            ∑' k, stepCost P X B k ∧
        (Measure.infinitePi fun a => poissonMeasure (pr P X a).toNNReal) A ≤
          (P.map fun ω a => X a ω) A + ∑' k, stepCost P X B k := fun A hA =>
    ⟨ge_of_tendsto' (by simpa using tendsto_const_nhds.add hlim) fun J => (hJ A hA J).1,
      ge_of_tendsto' (by simpa using tendsto_const_nhds.add hlim) fun J => (hJ A hA J).2⟩
  -- Conclude with a Hahn decomposition.
  rw [ofReal_tvDist]
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition (P.map fun ω a => X a ω)
    (Measure.infinitePi fun a => poissonMeasure (pr P X a).toNNReal)
  rw [hs.etvDist_eq]
  have h1 := tsub_le_iff_right.2 (add_comm (∑' k, stepCost P X B k) _ ▸
    (hbound s hs.measurableSet).2)
  have h2 := tsub_le_iff_right.2 (add_comm (∑' k, stepCost P X B k) _ ▸
    (hbound sᶜ hs.measurableSet.compl).1)
  calc _ ≤ ∑' k, stepCost P X B k + ∑' k, stepCost P X B k := add_le_add h1 h2
    _ = _ := by rw [tsum_stepCost]; ring

/-- **Poisson process approximation** (Arratia, Goldstein and Gordon 1989, Theorem 2): in the
dependent Bernoulli setting under a probability measure (nonempty countable `I`, measurable
`X_α ∈ {0, 1}`, every `p_α > 0`, `λ = ∑ p_α < ∞`, `α ∈ B_α`), the law of the process
`(X_α)_{α ∈ I}` and the law of independent Poisson variables `(Y_α)` of means `p_α` satisfy
`‖L(X) - L(Y)‖ ≤ 2(2b₁ + 2b₂ + b₃)`.

Source: Arratia, Goldstein and Gordon (1989), Theorem 2. -/
public theorem tvDist_process_le (P : Measure Ω) [IsProbabilityMeasure P]
    (X : I → Ω → ℕ) (B : I → Set I) (hX : BernoulliSetting P X B) :
    ENNReal.ofReal (tvDist (P.map fun ω a => X a ω)
        (Measure.infinitePi fun a => poissonMeasure (pr P X a).toNNReal)) ≤
      2 * (2 * b₁ P X B + 2 * b₂ P X B + b₃ P X B) := by
  -- Positive means with a finite sum have countable support, which here is all of `I`.
  have hsupport : (Function.support (pr P X)).Countable :=
    Summable.countable_support_ennreal hX.sum_ne_top
  have : Countable I := Set.countable_univ_iff.mp (hsupport.mono fun a _ => (hX.pos a).ne')
  exact tvDist_process_le_of_countable P X B hX.measurable hX.le_one hX.sum_ne_top hX.mem

end Main

end WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted
