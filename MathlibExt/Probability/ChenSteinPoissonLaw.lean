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

import MathlibExt.Probability.PoissonSteinSolution
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Topology.Instances.ENNReal.ENatENNReal

/-!
# Chen–Stein Poisson approximation for the number of occurrences

The first part of Theorem 1 of Arratia, Goldstein and Gordon: in the dependent Bernoulli setting
(`ProbabilityTheory.ChenStein.BernoulliSetting`) under a probability measure, the law of the count
`W = ∑_α X_α` (taken through `ENat.toNat`) and the Poisson law of mean `λ = ∑_α p_α` satisfy
`‖L(W) - L(Z)‖ ≤ 2[(b₁ + b₂)(1 - e^{-λ})/λ + b₃'(1 ∧ 1.4 λ^{-1/2})] ≤ 2(b₁ + b₂ + b₃)`.

The proof is the Chen–Stein argument. For a set `A ⊆ ℕ`, the solution `f` of the Stein equation
`λ f(k + 1) - k f(k) = 1_A(k) - P(Z ∈ A)` with `f(0) = 0` satisfies `|f| ≤ 1 ∧ 1.4 λ^{-1/2}` and
`|f(k + 1) - f(k)| ≤ (1 - e^{-λ})/λ` for `k ≥ 1`, as Lemma 1 gives for `h = 1_A`. Then
`P(W ∈ A) - P(Z ∈ A) = ∑_α E(p_α f(W + 1) - X_α f(W))`, and splitting each term at
`V_α = ∑_{β ∉ B_α} X_β`, a regrouping of the decomposition (12) in the proof of Theorem 1, bounds
it by the `α`-terms of `b₁`, `b₂` and `b₃'`. A Hahn decomposition turns the bound for sets into
the bound for `tvDist`, where the source takes the supremum over functions `h` with `‖h‖ = 1`.

## Main statement

* `tvDist_lawWToNat_poisson_le`: the bound of Theorem 1 on the total variation distance.

## Implementation notes

The source refers to Barbour and Eagleson (1983) for the proof of Lemma 1; the argument here is
different. The solution `f` is `ProbabilityTheory.poissonSteinSolution λ 1_A`, and the bound
`|f| ≤ 1 ∧ 1.4 λ^{-1/2}` is `ProbabilityTheory.abs_poissonSteinSolution_le`, which
`MathlibExt.Probability.PoissonSteinSolution` proves for every function with values in `[0, 1]`.
The bound on `f(k + 1) - f(k)` follows from the signs of the coefficients of the masses of `A`
below, at and above `k`, with the tail inequalities `(λ - k) P(Z ≤ k) ≤ λ P(Z = k)` and
`(k + 1 - λ) P(Z > k) ≤ λ P(Z = k)` and the bounds on the partial sums and tails of a Poisson mean
from that module.

## References

* [R. Arratia, L. Goldstein and L. Gordon, *Two Moments Suffice for Poisson Approximations: The
  Chen-Stein Method* (Theorem 1, p. 11; Lemma 1, p. 20; §5, pp. 21–22)][arratia1989two]
-/

public section

namespace WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted

open MeasureTheory ProbabilityTheory
open ProbabilityTheory.ChenStein
open scoped ENNReal

section Analytic

/-- `λ F(k - 1) ≤ k (F(k) - P(Z = 0))`, for `Z` Poisson of mean `λ` and `F(j) = P(Z ≤ j)`. -/
private theorem lam_mul_sum_range_le_sub {l : ℝ} (hl : 0 ≤ l) (k : ℕ) :
    l * ∑ i ∈ Finset.range k, poissonWeight l i ≤
      k * (∑ i ∈ Finset.range (k + 1), poissonWeight l i - poissonWeight l 0) := by
  rw [Finset.sum_range_succ', add_sub_cancel_right, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := succ_mul_poissonWeight_succ l i
  have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.mp hi
  nlinarith [poissonWeight_nonneg hl (i + 1)]

/-- `0 ≤ 1_A(i) ≤ 1`. -/
private theorem indicator_mem_Icc (A : Set ℕ) (i : ℕ) :
    A.indicator (1 : ℕ → ℝ) i ∈ Set.Icc 0 1 := by
  by_cases h : i ∈ A <;> simp [h]

/-- Real-arithmetic core of the bound on `Δ f`. -/
private theorem abs_delta_aux {l K π π' p0 F' G x e r : ℝ} (hl : 0 < l) (hK : 0 < K)
    (hπ : 0 < π) (hlK : l * π' = K * π) (hx0 : 0 ≤ x) (hxF : x ≤ F') (he0 : 0 ≤ e)
    (he1 : e ≤ 1) (hr0 : 0 ≤ r) (hrG : r ≤ G) (hsum : F' + π + G = 1)
    (hE1 : l * F' ≤ K * (F' + π)) (hE2 : (K + 1) * G ≤ l * (π + G))
    (hP5 : l * F' ≤ K * (F' + π - p0)) :
    |((x + e * π) - (x + e * π + r) * (F' + π)) / (l * π) -
        (x - (x + e * π + r) * F') / (l * π')| ≤ (1 - p0) / l := by
  have hF'0 : 0 ≤ F' := hx0.trans hxF
  rw [hlK]
  set D := K * ((x + e * π) - (x + e * π + r) * (F' + π)) - l * (x - (x + e * π + r) * F')
  have hDeq : ((x + e * π) - (x + e * π + r) * (F' + π)) / (l * π) -
      (x - (x + e * π + r) * F') / (K * π) = D / (l * K * π) := by
    simp only [D]; field_simp
  rw [hDeq, abs_div, abs_of_pos (show (0 : ℝ) < l * K * π by positivity),
    div_le_div_iff₀ (by positivity) hl]
  have hG : G = 1 - F' - π := by linarith
  have hD : D = x * (K * G - l * G - l * π) + e * (π * (K * G + l * F')) +
      r * (l * F' - K * (F' + π)) := by
    simp only [D]; rw [hG]; ring
  have cx : K * G - l * G - l * π ≤ 0 := by nlinarith
  have cr : l * F' - K * (F' + π) ≤ 0 := by linarith
  have hG0 : 0 ≤ G := hr0.trans hrG
  have cP : 0 ≤ π * (K * G + l * F') := by positivity
  have hup : D ≤ π * (K * G + l * F') := by
    rw [hD]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx0 cx, mul_nonpos_of_nonneg_of_nonpos hr0 cr,
      mul_le_of_le_one_left cP he1]
  have hlo : -(π * (K * G + l * F')) ≤ D := by
    rw [hD]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxF) cx,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hrG) cr, mul_nonneg he0 cP]
  have hP : π * (K * G + l * F') ≤ K * π * (1 - p0) := by
    have : K * G + l * F' ≤ K * (1 - p0) := by rw [hG]; linarith
    calc π * (K * G + l * F') ≤ π * (K * (1 - p0)) := mul_le_mul_of_nonneg_left this hπ.le
      _ = K * π * (1 - p0) := by ring
  have hDabs : |D| ≤ K * π * (1 - p0) := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |D| * l ≤ K * π * (1 - p0) * l := mul_le_mul_of_nonneg_right hDabs hl.le
    _ = (1 - p0) * (l * K * π) := by ring

/-- **Bound on the increments of the Stein solution** (Arratia, Goldstein and Gordon 1989,
Lemma 1, for `h = 1_A`): for `λ > 0`, the solution `f = poissonSteinSolution λ 1_A` satisfies
`|f(k + 2) - f(k + 1)| ≤ (1 - e^{-λ}) / λ`. -/
private theorem abs_poissonSteinSolution_indicator_sub_le {l : ℝ} (hl : 0 < l) (A : Set ℕ)
    (k : ℕ) :
    |poissonSteinSolution l (A.indicator 1) (k + 2) -
        poissonSteinSolution l (A.indicator 1) (k + 1)| ≤ (1 - Real.exp (-l)) / l := by
  have hu := indicator_mem_Icc A
  -- the partial sums and the tail beyond `k + 1` of the mean of `1_A`, and of the weights
  have htail := (summable_poissonWeight_mul hl.le hu).sum_add_tsum_nat_add (k + 2)
  have hsum := (hasSum_poissonWeight l).summable.sum_add_tsum_nat_add (k + 2)
  rw [(hasSum_poissonWeight l).tsum_eq] at hsum
  obtain ⟨hr0, hrG⟩ := tsum_poissonWeight_mul_nat_add_mem_Icc hl.le hu (k + 2)
  obtain ⟨hx0, hxF⟩ := sum_range_poissonWeight_mul_mem_Icc hl.le hu (k + 1)
  obtain ⟨he0, he1⟩ := hu (k + 1)
  have hnum : ∀ (c : ℝ) (m : ℕ),
      ∑ i ∈ Finset.range m, (A.indicator 1 i - c) * poissonWeight l i =
        ∑ i ∈ Finset.range m, poissonWeight l i * A.indicator 1 i -
          c * ∑ i ∈ Finset.range m, poissonWeight l i := fun c m => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [poissonSteinSolution]
  rw [hnum, hnum]
  rw [Finset.sum_range_succ (fun i => poissonWeight l i * A.indicator 1 i) (k + 1)] at htail ⊢
  rw [Finset.sum_range_succ (fun i => poissonWeight l i) (k + 1)] at hsum ⊢
  rw [mul_comm (poissonWeight l (k + 1)) (A.indicator 1 (k + 1))] at htail ⊢
  set c := ∑' n, poissonWeight l n * A.indicator 1 n
  set x := ∑ i ∈ Finset.range (k + 1), poissonWeight l i * A.indicator 1 i
  set F' := ∑ i ∈ Finset.range (k + 1), poissonWeight l i
  set G := ∑' i, poissonWeight l (i + (k + 2))
  set e := A.indicator (1 : ℕ → ℝ) (k + 1)
  set r := ∑' i, poissonWeight l (i + (k + 2)) * A.indicator 1 (i + (k + 2))
  have hc' : c = x + e * poissonWeight l (k + 1) + r := htail.symm
  have hE1 : l * F' ≤ (k + 1 : ℕ) * (F' + poissonWeight l (k + 1)) := by
    have h := sub_mul_sum_range_poissonWeight_le hl.le (k + 1)
    rw [Finset.sum_range_succ (fun i => poissonWeight l i) (k + 1)] at h
    push_cast at h ⊢
    linarith
  have hE2 : ((k + 1 : ℕ) + 1) * G ≤ l * (poissonWeight l (k + 1) + G) := by
    have h := sub_mul_tsum_poissonWeight_le hl.le (k + 1)
    push_cast at h ⊢
    linarith
  have hP5 := lam_mul_sum_range_le_sub hl.le (k + 1)
  rw [Finset.sum_range_succ (fun i => poissonWeight l i) (k + 1)] at hP5
  have hlK := succ_mul_poissonWeight_succ l k
  have hpk : poissonWeight l 0 = Real.exp (-l) := by simp [poissonWeight]
  rw [← hpk, hc']
  push_cast at hE1 hE2 hP5 hlK ⊢
  exact abs_delta_aux hl (by positivity) (poissonWeight_pos hl _) hlK.symm hx0 hxF he0 he1 hr0
    hrG hsum hE1 hE2 hP5

end Analytic

section Setting

/-- `λ = ∑_α p_α` in `ℝ`, as the sum of the means is finite. -/
private theorem lam_eq_tsum {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B) :
    lam P X = ∑' a, (pr P X a).toReal :=
  ENNReal.tsum_toReal_eq fun a => ne_top_of_tsum_ne_top hX.sum_ne_top a

private theorem lam_pos {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B) : 0 < lam P X := by
  obtain ⟨a⟩ := hX.nonempty
  exact ENNReal.toReal_pos ((hX.pos a).trans_le (le_tsum (pr P X) a)).ne' hX.sum_ne_top

private theorem measurable_toNat_W {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {P : Measure Ω} {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B) :
    Measurable fun ω => (W X ω).toNat :=
  (measurable_of_countable ENat.toNat).comp (measurable_tsum_natCast hX.measurable)

private theorem toENNReal_W {Ω I : Type*} (X : I → Ω → ℕ) (ω : Ω) :
    ((W X ω : ℕ∞) : ℝ≥0∞) = ∑' a, (X a ω : ℝ≥0∞) := by
  rw [W, toENNReal_tsum]; simp

/-- `W < ⊤` almost surely. -/
private theorem ae_W_lt_top {Ω I : Type*} [MeasurableSpace Ω] [Countable I] {P : Measure Ω}
    {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B) :
    ∀ᵐ ω ∂P, W X ω < ⊤ := by
  filter_upwards [ae_tsum_natCast_ne_top hX.measurable hX.sum_ne_top] with ω hω
  rw [← toENNReal_W] at hω
  exact lt_top_iff_ne_top.2 (ENat.toENNReal_ne_top.1 hω)

private theorem lawWToNat_real {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {P : Measure Ω} {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B)
    (A : Set ℕ) :
    (lawWToNat P X).real A = ∫ ω, A.indicator 1 (W X ω).toNat ∂P := by
  rw [← integral_indicator_one (MeasurableSet.of_discrete (s := A)), lawWToNat,
    integral_map (measurable_toNat_W hX).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]

private theorem hasSum_poissonMeasure_real {l : ℝ} (hl : 0 ≤ l) (A : Set ℕ) :
    HasSum (fun i => poissonWeight l i * A.indicator 1 i)
      ((poissonMeasure l.toNNReal).real A) := by
  have hi : Integrable (A.indicator (1 : ℕ → ℝ)) (poissonMeasure l.toNNReal) :=
    (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
  have h := hasSum_integral_poissonMeasure hi
  rw [integral_indicator_one MeasurableSet.of_discrete, Real.coe_toNNReal l hl] at h
  exact h

end Setting

section Stein

/-- Where `W < ⊤`: `W = U_α + V_α` and `U_α = X_α + Y_α` (through `ENat.toNat`), for the sums
`U_α`, `V_α` and `Y_α` over `B_α`, its complement and `B_α \ {α}`. -/
private theorem toNat_W_split {Ω I : Type*} {X : I → Ω → ℕ} {B : I → Set I}
    (hB : ∀ a, a ∈ B a) (a : I) {ω : Ω} (hω : W X ω < ⊤) :
    (W X ω).toNat = (∑' b : B a, (X b ω : ℕ∞)).toNat +
        (∑' b : ((B a)ᶜ : Set I), (X b ω : ℕ∞)).toNat ∧
      (∑' b : B a, (X b ω : ℕ∞)).toNat =
        X a ω + (∑' b : (B a \ {a} : Set I), (X b ω : ℕ∞)).toNat := by
  have h1 : W X ω = (∑' b : B a, (X b ω : ℕ∞)) + ∑' b : ((B a)ᶜ : Set I), (X b ω : ℕ∞) :=
    (CompleteLattice.summable.tsum_add_tsum_compl CompleteLattice.summable).symm
  have h2 : (∑' b : B a, (X b ω : ℕ∞)) =
      (X a ω : ℕ∞) + ∑' b : (B a \ {a} : Set I), (X b ω : ℕ∞) := by
    have h := tsum_insert (f := fun b => (X b ω : ℕ∞)) (s := B a \ {a}) (i := a) (by simp)
    rwa [Set.insert_sdiff_self_of_mem (hB a)] at h
  rw [h1] at hω
  obtain ⟨hU, hV⟩ := WithTop.add_ne_top.mp hω.ne
  have hY := (WithTop.add_ne_top.mp (h2 ▸ hU)).2
  refine ⟨by rw [h1, ENat.toNat_add hU hV], ?_⟩
  rw [h2, ENat.toNat_add (ENat.natCast_ne_top _) hY, ENat.toNat_natCast]

/-- The **Chen–Stein bound for one index** (Arratia, Goldstein and Gordon 1989, proof of
Theorem 1, with its terms regrouped): for `c₁ ≥ 0` and `f` with `|f| ≤ 1`, `|f(k + 1)| ≤ c₂` and
`|f(n + 1 + j) - f(n + 1)| ≤ c₁ j`, the term `|p_α E f(W + 1) - E X_α f(W)|` is at most
`c₁ p_α ∑_{β ∈ B_α} p_β + c₁ ∑_{β ∈ B_α \ {α}} E X_α X_β + c₂ E |E(X_α - p_α | V_α)|`, with
`V_α = ∑_{β ∉ B_α} X_β`. -/
private theorem eNorm_term_le {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Countable I]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : I → Ω → ℕ} {B : I → Set I}
    (hX : BernoulliSetting P X B) {f : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hf : ∀ k, |f k| ≤ 1) (hf₂ : ∀ k, |f (k + 1)| ≤ c₂)
    (hlip : ∀ n j : ℕ, |f (n + 1 + j) - f (n + 1)| ≤ c₁ * j) (a : I) :
    ‖(pr P X a).toReal * ∫ ω, f ((W X ω).toNat + 1) ∂P -
        ∫ ω, (X a ω : ℝ) * f (W X ω).toNat ∂P‖ₑ ≤
      ENNReal.ofReal c₁ * (pr P X a * ∑' b : B a, pr P X b) +
        ENNReal.ofReal c₁ * ∑' b : (B a \ {a} : Set I), ∫⁻ ω, (X a ω * X b ω : ℝ≥0∞) ∂P +
        ENNReal.ofReal c₂ *
          ∫⁻ ω, ‖P[fun ω => (X a ω : ℝ) - (pr P X a).toReal | outsideSumSigma X B a] ω‖ₑ ∂P := by
  set p := (pr P X a).toReal with hp
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by
    rw [hp]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using pr_le_one hX.le_one a)
  have hofp : ENNReal.ofReal p = pr P X a := ENNReal.ofReal_toReal (pr_ne_top hX.le_one a)
  set N : Ω → ℕ := fun ω => (W X ω).toNat
  set Vf : Ω → ℕ∞ := fun ω => ∑' b : ((B a)ᶜ : Set I), (X b ω : ℕ∞)
  set V : Ω → ℕ := fun ω => (Vf ω).toNat
  set U : Ω → ℕ := fun ω => (∑' b : B a, (X b ω : ℕ∞)).toNat
  set Y : Ω → ℕ := fun ω => (∑' b : (B a \ {a} : Set I), (X b ω : ℕ∞)).toNat
  have hNm : Measurable N := measurable_toNat_W hX
  have hVfm : Measurable Vf := measurable_tsum_natCast fun b => hX.measurable b
  have hVm : Measurable V := (measurable_of_countable ENat.toNat).comp hVfm
  have hXa : Measurable fun ω => (X a ω : ℝ) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (hX.measurable a)
  have hfN : Measurable fun ω => f (N ω) := (measurable_of_countable f).comp hNm
  have hfN1 : Measurable fun ω => f (N ω + 1) :=
    (measurable_of_countable fun n => f (n + 1)).comp hNm
  have hfV1 : Measurable fun ω => f (V ω + 1) :=
    (measurable_of_countable fun n => f (n + 1)).comp hVm
  have hX1 : ∀ ω, (X a ω : ℝ) ≤ 1 := fun ω => by exact_mod_cast hX.le_one a ω
  have hX0 : ∀ ω, (0 : ℝ) ≤ X a ω := fun ω => Nat.cast_nonneg _
  have hsplit : ∀ ω, W X ω < ⊤ → N ω = U ω + V ω ∧ U ω = X a ω + Y ω :=
    fun ω hω => toNat_W_split hX.mem a hω
  have hcast : ∀ s : ℕ∞, ((s.toNat : ℕ) : ℝ≥0∞) ≤ (s : ℝ≥0∞) := fun s =>
    ENat.toENNReal_le.2 (ENat.natCast_toNat_le_self s)
  -- integrability of the pieces, all bounded
  have iU : Integrable (fun ω => p * (f (N ω + 1) - f (V ω + 1))) P :=
    Integrable.of_bound (measurable_const.mul (hfN1.sub hfV1)).aestronglyMeasurable 2
      (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0]
      have := (abs_sub _ _).trans (add_le_add (hf (N ω + 1)) (hf (V ω + 1)))
      nlinarith [abs_nonneg (f (N ω + 1) - f (V ω + 1))])
  have iV : Integrable (fun ω => (p - X a ω) * f (V ω + 1)) P :=
    Integrable.of_bound ((measurable_const.sub hXa).mul hfV1).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |p - X a ω| ≤ 1 := abs_le.mpr ⟨by linarith [hX1 ω], by linarith [hX0 ω]⟩
      nlinarith [abs_nonneg (p - X a ω), abs_nonneg (f (V ω + 1)), hf (V ω + 1)])
  have iY : Integrable (fun ω => (X a ω : ℝ) * (f (V ω + 1) - f (N ω))) P :=
    Integrable.of_bound (hXa.mul (hfV1.sub hfN)).aestronglyMeasurable 2 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hX0 ω)]
      have := (abs_sub _ _).trans (add_le_add (hf (V ω + 1)) (hf (N ω)))
      nlinarith [abs_nonneg (f (V ω + 1) - f (N ω)), hX1 ω, hX0 ω])
  have iN1 : Integrable (fun ω => f (N ω + 1)) P :=
    Integrable.of_bound hfN1.aestronglyMeasurable 1 (ae_of_all _ fun ω => hf _)
  have iXN : Integrable (fun ω => (X a ω : ℝ) * f (N ω)) P :=
    Integrable.of_bound (hXa.mul hfN).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hX0 ω)]
      nlinarith [abs_nonneg (f (N ω)), hf (N ω), hX1 ω, hX0 ω])
  -- a regrouping of the decomposition (12) of Arratia, Goldstein and Gordon
  have hdec : p * ∫ ω, f (N ω + 1) ∂P - ∫ ω, (X a ω : ℝ) * f (N ω) ∂P =
      (∫ ω, p * (f (N ω + 1) - f (V ω + 1)) ∂P +
          ∫ ω, (X a ω : ℝ) * (f (V ω + 1) - f (N ω)) ∂P) +
        ∫ ω, (p - X a ω) * f (V ω + 1) ∂P := by
    have iUY : Integrable (fun ω => p * (f (N ω + 1) - f (V ω + 1)) +
        (X a ω : ℝ) * (f (V ω + 1) - f (N ω))) P := iU.add iY
    rw [← integral_add iU iY, ← integral_add iUY iV, ← integral_const_mul,
      ← integral_sub (iN1.const_mul p) iXN]
    congr 1; ext ω; ring
  -- the `b₁` term
  have hU_le : ∀ ω, (U ω : ℝ≥0∞) ≤ ∑' b : B a, (X b ω : ℝ≥0∞) := fun ω => by
    refine (hcast _).trans_eq ?_
    rw [toENNReal_tsum]; simp
  have hbU : ‖∫ ω, p * (f (N ω + 1) - f (V ω + 1)) ∂P‖ₑ ≤
      ENNReal.ofReal c₁ * (pr P X a * ∑' b : B a, pr P X b) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ ω, ‖p * (f (N ω + 1) - f (V ω + 1))‖ₑ ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal c₁ * (pr P X a * ∑' b : B a, (X b ω : ℝ≥0∞)) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_W_lt_top hX] with ω hω
          obtain ⟨hs1, -⟩ := hsplit ω hω
          have hl := hlip (V ω) (U ω)
          rw [show V ω + 1 + U ω = N ω + 1 by omega] at hl
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hp0]
          calc ENNReal.ofReal (p * |f (N ω + 1) - f (V ω + 1)|)
              ≤ ENNReal.ofReal (c₁ * (p * U ω)) :=
                ENNReal.ofReal_le_ofReal (by nlinarith)
            _ = ENNReal.ofReal c₁ * (pr P X a * (U ω : ℝ≥0∞)) := by
                rw [ENNReal.ofReal_mul hc₁, ENNReal.ofReal_mul hp0, hofp, ENNReal.ofReal_natCast]
            _ ≤ _ := by gcongr; exact hU_le ω
      _ = ENNReal.ofReal c₁ * (pr P X a * ∑' b : B a, pr P X b) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ (pr_ne_top hX.le_one a),
            lintegral_tsum (f := fun (b : B a) ω => (X b ω : ℝ≥0∞)) fun b =>
              ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
                (hX.measurable b)).aemeasurable]
          rfl
  -- the `b₂` term
  have hY_le : ∀ ω, (Y ω : ℝ≥0∞) ≤ ∑' b : (B a \ {a} : Set I), (X b ω : ℝ≥0∞) := fun ω => by
    refine (hcast _).trans_eq ?_
    rw [toENNReal_tsum]; simp
  have hbY : ‖∫ ω, (X a ω : ℝ) * (f (V ω + 1) - f (N ω)) ∂P‖ₑ ≤
      ENNReal.ofReal c₁ * ∑' b : (B a \ {a} : Set I), ∫⁻ ω, (X a ω * X b ω : ℝ≥0∞) ∂P := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ ω, ‖(X a ω : ℝ) * (f (V ω + 1) - f (N ω))‖ₑ ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal c₁ *
            ∑' b : (B a \ {a} : Set I), (X a ω * X b ω : ℝ≥0∞) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_W_lt_top hX] with ω hω
          obtain ⟨hs1, hs2⟩ := hsplit ω hω
          rw [ENNReal.tsum_mul_left]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hX.le_one a ω) with h0 | h1
          · simp [h0]
          · have hl := hlip (V ω) (Y ω)
            rw [show V ω + 1 + Y ω = N ω by omega] at hl
            rw [h1, Nat.cast_one, one_mul, Nat.cast_one, one_mul, Real.eNorm_eq_ofReal_abs,
              abs_sub_comm]
            calc ENNReal.ofReal |f (N ω) - f (V ω + 1)| ≤ ENNReal.ofReal (c₁ * Y ω) :=
                  ENNReal.ofReal_le_ofReal hl
              _ = ENNReal.ofReal c₁ * (Y ω : ℝ≥0∞) := by
                  rw [ENNReal.ofReal_mul hc₁, ENNReal.ofReal_natCast]
              _ ≤ _ := by gcongr; exact hY_le ω
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_tsum (f := fun (b : (B a \ {a} : Set I)) ω =>
              (X a ω : ℝ≥0∞) * (X b ω : ℝ≥0∞)) fun b =>
            (((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
              (hX.measurable a)).mul ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
                (hX.measurable b))).aemeasurable]
  -- the `b₃'` term, through the conditional expectation given `V_α`
  have hm : outsideSumSigma X B a ≤ mΩ := hVfm.comap_le
  set ψ : Ω → ℝ := fun ω => (X a ω : ℝ) - p
  have hψi : Integrable ψ P :=
    Integrable.of_bound (hXa.sub measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun ω =>
      abs_le.mpr ⟨by linarith [hX0 ω], by linarith [hX1 ω]⟩)
  have hφm : StronglyMeasurable[outsideSumSigma X B a] fun ω => f (V ω + 1) := by
    have : Measurable[outsideSumSigma X B a] fun ω => f (V ω + 1) :=
      (measurable_of_countable fun s : ℕ∞ => f (s.toNat + 1)).comp (comap_measurable Vf)
    exact this.stronglyMeasurable
  have hce := condExp_stronglyMeasurable_mul_of_bound hm hφm hψi 1
    (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hf _))
  have hT2 : ∫ ω, (p - X a ω) * f (V ω + 1) ∂P =
      -∫ ω, f (V ω + 1) * P[ψ | outsideSumSigma X B a] ω ∂P := by
    calc ∫ ω, (p - X a ω) * f (V ω + 1) ∂P
        = -∫ ω, ((fun ω => f (V ω + 1)) * ψ) ω ∂P := by
          rw [← integral_neg]; congr 1; ext ω; simp only [Pi.mul_apply, ψ]; ring
      _ = -∫ ω, P[(fun ω => f (V ω + 1)) * ψ | outsideSumSigma X B a] ω ∂P := by
          rw [integral_condExp hm]
      _ = -∫ ω, f (V ω + 1) * P[ψ | outsideSumSigma X B a] ω ∂P := by
          rw [integral_congr_ae hce]; rfl
  have hbV : ‖∫ ω, (p - X a ω) * f (V ω + 1) ∂P‖ₑ ≤
      ENNReal.ofReal c₂ * ∫⁻ ω, ‖P[ψ | outsideSumSigma X B a] ω‖ₑ ∂P := by
    rw [hT2, eNorm_neg]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (f _)]
    gcongr
    exact hf₂ _
  rw [hdec]
  exact (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add hbU hbY)) hbV)

end Stein

section Main

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- The **Chen–Stein bound for one set** (Arratia, Goldstein and Gordon 1989, proof of
Theorem 1): `|P(W ∈ A) - P(Z ∈ A)| ≤ (b₁ + b₂)(1 - e^{-λ})/λ + b₃'(1 ∧ 1.4 λ^{-1/2})`. -/
private theorem ofReal_abs_lawWToNat_sub_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B) (A : Set ℕ) :
    ENNReal.ofReal |(lawWToNat P X).real A - (poissonMeasure (lam P X).toNNReal).real A| ≤
      (b₁ P X B + b₂ P X B) * ENNReal.ofReal ((1 - Real.exp (-lam P X)) / lam P X) +
        b₃' P X B * ENNReal.ofReal (min 1 (1.4 / Real.sqrt (lam P X))) := by
  have : Countable I := hX.countable
  have hl : 0 < lam P X := lam_pos hX
  have hcu : ∑' n, poissonWeight (lam P X) n * A.indicator 1 n =
      (poissonMeasure (lam P X).toNNReal).real A :=
    (hasSum_poissonMeasure_real hl.le A).tsum_eq
  set c := (poissonMeasure (lam P X).toNNReal).real A
  set f := poissonSteinSolution (lam P X) (A.indicator 1)
  set c₁ := (1 - Real.exp (-lam P X)) / lam P X
  set c₂ := min 1 (1.4 / Real.sqrt (lam P X))
  have hc₁ : 0 ≤ c₁ :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl.le))) hl.le
  have hf₀ : ∀ k, |f k| ≤ c₂ :=
    abs_poissonSteinSolution_le hl (indicator_mem_Icc A)
  have hf₂ : ∀ k, |f (k + 1)| ≤ c₂ := fun k => hf₀ (k + 1)
  have hf : ∀ k, |f k| ≤ 1 := fun k => (hf₀ k).trans (min_le_left _ _)
  have hlip : ∀ n j : ℕ, |f (n + 1 + j) - f (n + 1)| ≤ c₁ * j := by
    intro n j
    induction j with
    | zero => simp
    | succ j ih =>
      have h := abs_poissonSteinSolution_indicator_sub_le hl A (n + j)
      rw [show n + j + 2 = n + 1 + (j + 1) by omega, show n + j + 1 = n + 1 + j by omega] at h
      calc |f (n + 1 + (j + 1)) - f (n + 1)|
          ≤ |f (n + 1 + (j + 1)) - f (n + 1 + j)| + |f (n + 1 + j) - f (n + 1)| :=
            abs_sub_le _ _ _
        _ ≤ c₁ + c₁ * j := add_le_add h ih
        _ = c₁ * ((j + 1 : ℕ) : ℝ) := by push_cast; ring
  -- the Stein identity `P(W ∈ A) - P(Z ∈ A) = ∑_α (p_α E f(W + 1) - E X_α f(W))`
  set N : Ω → ℕ := fun ω => (W X ω).toNat
  have hNm : Measurable N := measurable_toNat_W hX
  have hfN : Measurable fun ω => f (N ω) := (measurable_of_countable f).comp hNm
  have hfN1 : Measurable fun ω => f (N ω + 1) :=
    (measurable_of_countable fun n => f (n + 1)).comp hNm
  have iA : Integrable (fun ω => A.indicator (1 : ℕ → ℝ) (N ω)) P :=
    Integrable.of_bound
      ((measurable_of_countable (A.indicator (1 : ℕ → ℝ))).comp hNm).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        obtain ⟨h0, h1⟩ := indicator_mem_Icc A (N ω)
        rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  have iN1 : Integrable (fun ω => f (N ω + 1)) P :=
    Integrable.of_bound hfN1.aestronglyMeasurable 1 (ae_of_all _ fun ω => hf _)
  have iW : Integrable (fun ω => (N ω : ℝ)) P :=
    integrable_toNat_tsum_natCast hX.measurable hX.sum_ne_top
  have iNf : Integrable (fun ω => (N ω : ℝ) * f (N ω)) P := by
    refine Integrable.mono' iW (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      hNm).mul hfN).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hf _)
  have hXf : ∀ a ω, ‖(X a ω : ℝ) * f (N ω)‖ₑ ≤ (X a ω : ℝ≥0∞) := fun a ω => by
    rw [eNorm_mul, Real.eNorm_natCast]
    calc (X a ω : ℝ≥0∞) * ‖f (N ω)‖ₑ ≤ (X a ω : ℝ≥0∞) * 1 := by
          gcongr; rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_one.mpr (hf _)
      _ = (X a ω : ℝ≥0∞) := mul_one _
  have h1 : (lawWToNat P X).real A - c =
      lam P X * ∫ ω, f (N ω + 1) ∂P - ∫ ω, (N ω : ℝ) * f (N ω) ∂P := by
    calc (lawWToNat P X).real A - c = ∫ ω, (A.indicator (1 : ℕ → ℝ) (N ω) - c) ∂P := by
          rw [lawWToNat_real hX A, integral_sub iA (integrable_const c), integral_const,
            probReal_univ, one_smul]
      _ = ∫ ω, (lam P X * f (N ω + 1) - (N ω : ℝ) * f (N ω)) ∂P := by
          congr 1; ext ω; rw [← hcu]; exact (poissonSteinSolution_eq hl _ (N ω)).symm
      _ = lam P X * ∫ ω, f (N ω + 1) ∂P - ∫ ω, (N ω : ℝ) * f (N ω) ∂P := by
          rw [integral_sub (iN1.const_mul _) iNf, integral_const_mul]
  have h2 : ∫ ω, (N ω : ℝ) * f (N ω) ∂P = ∑' a, ∫ ω, (X a ω : ℝ) * f (N ω) ∂P := by
    have hpt : ∀ ω, (N ω : ℝ) * f (N ω) = ∑' a, (X a ω : ℝ) * f (N ω) := fun ω => by
      rw [tsum_mul_right, ← toNat_tsum_natCast]; rfl
    simp_rw [hpt]
    refine integral_tsum (fun a =>
      (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (hX.measurable a)).mul
        hfN).aestronglyMeasurable) ?_
    exact ne_top_of_le_ne_top hX.sum_ne_top
      (tsum_le_tsum fun a => lintegral_mono fun ω => hXf a ω)
  have hs1 : Summable fun a => (pr P X a).toReal * ∫ ω, f (N ω + 1) ∂P :=
    (ENNReal.summable_toReal hX.sum_ne_top).mul_right _
  have hs2 : Summable fun a => ∫ ω, (X a ω : ℝ) * f (N ω) ∂P := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal hX.sum_ne_top) fun a => ?_
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono (pr_ne_top hX.le_one a)
      ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω => hXf a ω))
  have hid : (lawWToNat P X).real A - c = ∑' a, ((pr P X a).toReal * ∫ ω, f (N ω + 1) ∂P -
      ∫ ω, (X a ω : ℝ) * f (N ω) ∂P) := by
    rw [h1, h2, hs1.tsum_sub hs2, tsum_mul_right, ← lam_eq_tsum hX]
  -- summing the bounds of `eNorm_term_le`
  rw [← Real.eNorm_eq_ofReal_abs, hid]
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  refine (tsum_le_tsum fun a => eNorm_term_le hX hc₁ hf hf₂ hlip a).trans (le_of_eq ?_)
  have e1 : ∑' a, pr P X a * ∑' b : B a, pr P X b = b₁ P X B := by
    simp only [b₁, ENNReal.tsum_mul_left]
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, e1]
  simp only [b₂, b₃']
  ring

/-- **Poisson approximation for the number of occurrences** (Arratia, Goldstein and Gordon 1989,
Theorem 1, first part): in the dependent Bernoulli setting under a probability measure
(nonempty countable `I`, measurable `X_α ∈ {0, 1}`, every `p_α > 0`, `λ = ∑ p_α < ∞`,
`α ∈ B_α`; then `λ > 0`), with `Z` Poisson of mean `λ` and `L(W)` the law of `W.toNat` (equal to
the law of `W`, as `W < ⊤` almost surely),
`‖L(W) - L(Z)‖ ≤ 2[(b₁ + b₂)(1 - e^{-λ})/λ + b₃'(1 ∧ 1.4 λ^{-1/2})] ≤ 2(b₁ + b₂ + b₃)`.

Source: Arratia, Goldstein and Gordon (1989), Theorem 1. -/
public theorem tvDist_lawWToNat_poisson_le (P : Measure Ω) [IsProbabilityMeasure P]
    (X : I → Ω → ℕ) (B : I → Set I) (hX : BernoulliSetting P X B) :
    ENNReal.ofReal (tvDist (lawWToNat P X) (poissonMeasure (lam P X).toNNReal)) ≤
        2 * ((b₁ P X B + b₂ P X B) *
            ENNReal.ofReal ((1 - Real.exp (-lam P X)) / lam P X) +
          b₃' P X B * ENNReal.ofReal (min 1 (1.4 / Real.sqrt (lam P X)))) ∧
      2 * ((b₁ P X B + b₂ P X B) *
            ENNReal.ofReal ((1 - Real.exp (-lam P X)) / lam P X) +
          b₃' P X B * ENNReal.ofReal (min 1 (1.4 / Real.sqrt (lam P X)))) ≤
        2 * (b₁ P X B + b₂ P X B + b₃ P X B) := by
  have hl : 0 < lam P X := lam_pos hX
  refine ⟨?_, ?_⟩
  · have : IsProbabilityMeasure (lawWToNat P X) := by unfold lawWToNat; infer_instance
    obtain ⟨s, hs⟩ :=
      exists_isHahnDecomposition (lawWToNat P X) (poissonMeasure (lam P X).toNNReal)
    have h1 := ofReal_abs_lawWToNat_sub_le hX s
    have h2 := ofReal_abs_lawWToNat_sub_le hX sᶜ
    rw [hs.tvDist_eq]
    set R := (b₁ P X B + b₂ P X B) * ENNReal.ofReal ((1 - Real.exp (-lam P X)) / lam P X) +
      b₃' P X B * ENNReal.ofReal (min 1 (1.4 / Real.sqrt (lam P X)))
    set μ := lawWToNat P X
    set ν := poissonMeasure (lam P X).toNNReal
    calc ENNReal.ofReal (ν.real s - μ.real s + (μ.real sᶜ - ν.real sᶜ))
        ≤ ENNReal.ofReal (|μ.real s - ν.real s| + |μ.real sᶜ - ν.real sᶜ|) := by
          refine ENNReal.ofReal_le_ofReal (add_le_add ?_ (le_abs_self _))
          rw [abs_sub_comm]; exact le_abs_self _
      _ = ENNReal.ofReal |μ.real s - ν.real s| + ENNReal.ofReal |μ.real sᶜ - ν.real sᶜ| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ R + R := add_le_add h1 h2
      _ = 2 * R := (two_mul R).symm
  · have h₁ : ENNReal.ofReal ((1 - Real.exp (-lam P X)) / lam P X) ≤ 1 := by
      rw [ENNReal.ofReal_le_one, div_le_one hl]
      linarith [Real.add_one_le_exp (-lam P X)]
    have h₂ : ENNReal.ofReal (min 1 (1.4 / Real.sqrt (lam P X))) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (min_le_left _ _)
    have h₃ := b₃'_le_b₃ P X B hX
    refine mul_le_mul_right (add_le_add ?_ ?_) 2
    · exact mul_le_of_le_one_right zero_le h₁
    · exact (mul_le_of_le_one_right zero_le h₂).trans h₃

end Main

end WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted
