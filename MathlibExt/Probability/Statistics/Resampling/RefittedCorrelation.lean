/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.Statistics.Nonparametric.EmpiricalCDFPointwise
public import MathlibExt.Probability.Statistics.Nonparametric.EmpiricalPValue

/-!
# Refitted correlations and empirical upper tails

A partial reconstruction takes a finite real vector to a predicted vector on the same index set.
Its score is the signed Pearson correlation between the input and its own prediction. Empty,
singleton and constant data have no score; an unsuccessful reconstruction has no score either.

The draw index `Fin I` labels positions, not distinct values. Repeated inputs count repeatedly.
The raw tail is the empirical CDF of the negated draw scores at the negated observed score:
this counts ties, unlike one minus the empirical CDF at the observation. No sampling law is part
of this definition. In particular it is not the plus-one rank p-value and need not be valid as a
test p-value. The last two results concern estimation of a tail probability at a **fixed**
threshold, under explicit product or independence hypotheses on the scores.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.RefittedCorrelation

open MathlibExt.Probability.FiniteProbability
open ProbabilityTheory MeasureTheory

variable {ι : Type*} [Fintype ι]

private theorem sxy_pos_iff_varies (x : ι → ℝ) :
    0 < sxy x x ↔ ∃ i j, x i ≠ x j := by
  classical
  constructor
  · intro hp
    by_contra! hc
    have hv := (sampleVar_eq_zero_iff (x := x)).2 hc
    have hz := sub_sampleMean_eq_zero_of_sampleVar_eq_zero hv
    simp [sxy_self_eq, hz] at hp
  · rintro ⟨i, j, hij⟩
    by_contra! hn
    have hz := le_antisymm hn (sxy_self_nonneg x)
    exact hij ((sub_eq_zero.mp (sub_sampleMean_eq_zero_of_sxy_self_eq_zero hz i)).trans
      (sub_eq_zero.mp (sub_sampleMean_eq_zero_of_sxy_self_eq_zero hz j)).symm)

/-- The centered Pearson denominator is strictly positive exactly when each vector has two
unequal coordinates. No nonemptiness assumption is needed. -/
theorem pearsonDenominator_pos_iff (x y : ι → ℝ) :
    0 < Real.sqrt (sxy x x * sxy y y) ↔ (∃ i j, x i ≠ x j) ∧ (∃ i j, y i ≠ y j) := by
  rw [← sxy_pos_iff_varies x, ← sxy_pos_iff_varies y, Real.sqrt_pos, mul_pos_iff]
  simp [not_lt_of_ge (sxy_self_nonneg x)]

/-- The signed centered cross-product divided by the geometric mean of the two centered sums
of squares, or `none` when either vector is constant. -/
noncomputable def signedPearson? (x y : ι → ℝ) : Option ℝ :=
  if 0 < Real.sqrt (sxy x x * sxy y y) then
    some (sxy x y / Real.sqrt (sxy x x * sxy y y)) else none

/-- Every defined signed correlation lies in the closed interval `[-1, 1]`. -/
theorem signedPearson_mem_Icc {x y : ι → ℝ} {r : ℝ} (hr : signedPearson? x y = some r) :
    r ∈ Set.Icc (-1) 1 := by
  by_cases hp : 0 < Real.sqrt (sxy x x * sxy y y)
  · simp only [signedPearson?, ite_eq_left hp, Option.some.injEq] at hr
    rw [← hr]
    apply abs_le.mp
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    have hcs : sxy x y ^ 2 ≤ sxy x x * sxy y y := by
      rw [sxy_self_eq x, sxy_self_eq y]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i => x i - sampleMean x) (fun i => y i - sampleMean y)
    have hs := Real.sq_sqrt (mul_nonneg (sxy_self_nonneg x) (sxy_self_nonneg y))
    simpa only [abs_of_pos hp] using (sq_le_sq.mp (hcs.trans_eq hs.symm))
  · simp [signedPearson?, hp] at hr

/-- The refitted score of `x`: `signedPearson? x y` when `fit x = some y`, and `none` when the fit
fails. -/
noncomputable def refittedScore? (fit : (ι → ℝ) → Option (ι → ℝ)) (x : ι → ℝ) : Option ℝ :=
  (fit x).bind (signedPearson? x)

theorem refittedScore_isSome_iff (fit : (ι → ℝ) → Option (ι → ℝ)) (x : ι → ℝ) :
    (refittedScore? fit x).isSome = true ↔
      ∃ y, fit x = some y ∧ (∃ i j, x i ≠ x j) ∧ (∃ i j, y i ≠ y j) := by
  simp only [← pearsonDenominator_pos_iff]
  cases hf : fit x with
  | none => simp [refittedScore?, hf]
  | some y =>
    by_cases hp : 0 < Real.sqrt (sxy x x * sxy y y)
    · simpa [refittedScore?, hf, signedPearson?, hp] using (Real.sqrt_pos.mp hp)
    · have hn : sxy x x * sxy y y ≤ 0 := le_of_not_gt fun h => hp (Real.sqrt_pos.mpr h)
      simpa [refittedScore?, hf, signedPearson?, hp] using hn

variable {I : ℕ}

/-- The inclusive upper-tail fraction of `I > 0` scores `d` at threshold `t`, with no pseudocount:
`#{j | t ≤ d j} / I`. -/
noncomputable def rawUpperTail (_hI : 0 < I) (t : ℝ) (d : Fin I → ℝ) : ℝ :=
  empCDF (fun j => -d j) (-t)

theorem rawUpperTail_eq_count (hI : 0 < I) (t : ℝ) (d : Fin I → ℝ) :
    rawUpperTail hI t d = ((Finset.univ.filter fun j => t ≤ d j).card : ℝ) / I := by
  simp [rawUpperTail, empCDF]

theorem rawUpperTail_mem_Icc (hI : 0 < I) (t : ℝ) (d : Fin I → ℝ) :
    rawUpperTail hI t d ∈ Set.Icc 0 1 := by
  rw [rawUpperTail_eq_count, Set.mem_Icc]
  constructor
  · positivity
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hI : (0 : ℝ) < I), one_mul]
    have hc := Finset.card_le_card (Finset.filter_subset (fun j => t ≤ d j) Finset.univ)
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    exact_mod_cast hc

/-- At any fixed threshold the attainable raw fractions are exactly `k / I` for `0 ≤ k ≤ I`.
For the reverse inclusion, tie the first `k` scores at the threshold and put all others below. -/
theorem range_rawUpperTail (hI : 0 < I) (t : ℝ) :
    Set.range (rawUpperTail hI t) = {r | ∃ k : ℕ, k ≤ I ∧ r = (k : ℝ) / I} := by
  ext r
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨(Finset.univ.filter fun j => t ≤ d j).card, ?_, rawUpperTail_eq_count hI t d⟩
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.filter_subset (fun j => t ≤ d j) Finset.univ)
  · rintro ⟨k, hk, rfl⟩
    let d (j : Fin I) : ℝ := if j.val < k then t else t - 1
    refine ⟨d, ?_⟩
    have hc : (Finset.univ : Finset (Fin k)).card = (Finset.univ.filter fun j => t ≤ d j).card := by
      refine Finset.card_bij (fun j _ => (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin I))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [d, j.isLt]⟩)
        (fun _ _ _ _ he => by
          have hv := congrArg (fun z : Fin I => z.val) he
          exact Fin.ext hv) ?_
      intro j hj
      have hlt : j.val < k := by
        by_contra h
        have hv := (Finset.mem_filter.mp hj).2
        change t ≤ (if j.val < k then t else t - 1) at hv
        rw [ite_eq_right h] at hv
        linarith
      exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [rawUpperTail_eq_count, ← hc, Finset.card_univ, Fintype.card_fin]

/-- The amount added by the plus-one correction is `(1 - raw) / (I + 1)`. Thus the two
statistics agree at `raw = 1`, not at `raw = 0`. This is a count identity, not a null law. -/
theorem empiricalPValue_sub_rawUpperTail (hI : 0 < I) (t : ℝ) (d : Fin I → ℝ) :
    empiricalPValue t d - rawUpperTail hI t d = (1 - rawUpperTail hI t d) / (I + 1) := by
  have hi : (I : ℝ) ≠ 0 := (Nat.cast_pos.mpr hI).ne'
  have hi' : (I : ℝ) + 1 ≠ 0 := by positivity
  simp only [empiricalPValue, Fintype.card_fin, rawUpperTail_eq_count]
  field_simp [hi, hi']
  ring

theorem empiricalPValue_eq_rawUpperTail_iff (hI : 0 < I) (t : ℝ) (d : Fin I → ℝ) :
    empiricalPValue t d = rawUpperTail hI t d ↔ rawUpperTail hI t d = 1 := by
  have he := empiricalPValue_sub_rawUpperTail hI t d
  constructor
  · intro h
    rw [h, sub_self] at he
    have hn : (I : ℝ) + 1 ≠ 0 := by positivity
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right hn)).symm
  · intro h
    apply sub_eq_zero.mp
    rw [he, h, sub_self, zero_div]

open Classical in
/-- The raw upper tail of partial scores: `some (rawUpperTail t d)` when the observed score
`t` and every draw score `d j` exist, and `none` otherwise. -/
noncomputable def completeUpperTail? (hI : 0 < I) (t : Option ℝ) (d : Fin I → Option ℝ) :
    Option ℝ :=
  t.bind fun r =>
    if h : ∀ j, (d j).isSome = true then some (rawUpperTail hI r fun j => (d j).get (h j))
    else none

theorem completeUpperTail_eq_none_iff (hI : 0 < I) (t : Option ℝ) (d : Fin I → Option ℝ) :
    completeUpperTail? hI t d = none ↔ t = none ∨ ∃ j, d j = none := by
  classical
  cases t with
  | none => simp [completeUpperTail?]
  | some r =>
    by_cases h : ∀ j, (d j).isSome = true
    · have hn : ¬ ∃ j, d j = none := by
        rintro ⟨j, hj⟩
        simpa [hj] using h j
      simp [completeUpperTail?, h, hn]
    · have hn : ∃ j, d j = none := by
        by_contra! hall
        apply h
        intro j
        cases hj : d j with
        | none => exact (hall j hj).elim
        | some s => rfl
      simp [completeUpperTail?, h, hn]

/-- The refitted upper tail: `some (rawUpperTail t d)` when the observed refitted score
`t = refittedScore? fit x` and every draw's refitted score `d j = refittedScore? fit (draw j)`
exist, and `none` otherwise. `Fin I` retains multiplicities; no draw generator is assumed. -/
noncomputable def refittedUpperTail? (hI : 0 < I) (fit : (ι → ℝ) → Option (ι → ℝ))
    (x : ι → ℝ) (draw : Fin I → ι → ℝ) : Option ℝ :=
  completeUpperTail? hI (refittedScore? fit x) fun j => refittedScore? fit (draw j)

theorem refittedUpperTail_of_scores (hI : 0 < I) {fit : (ι → ℝ) → Option (ι → ℝ)}
    {x : ι → ℝ} {draw : Fin I → ι → ℝ} {t : ℝ} {d : Fin I → ℝ}
    (hx : refittedScore? fit x = some t) (hd : ∀ j, refittedScore? fit (draw j) = some (d j)) :
    refittedUpperTail? hI fit x draw = some (rawUpperTail hI t d) := by
  have he : (fun j => refittedScore? fit (draw j)) = fun j => some (d j) := funext hd
  rw [refittedUpperTail?, hx, he]
  simp [completeUpperTail?]

/-- For a fixed threshold and independent draws with replacement from a finite mass function,
the expected raw fraction is the one-draw upper-tail probability, including atoms at the
threshold. -/
theorem expectation_rawUpperTail {α : Type*} [Fintype α] (hI : 0 < I) (p : PMF α)
    (s : α → ℝ) (t : ℝ) :
    expectation (fun ω : Fin I → α => ∏ i, (p (ω i)).toReal)
        (fun ω => rawUpperTail hI t fun i => s (ω i)) =
      prob (fun a => (p a).toReal) (Finset.univ.filter fun a => t ≤ s a) := by
  let : Nonempty (Fin I) := ⟨⟨0, hI⟩⟩
  have hm (v : Fin I → ℝ) : rawUpperTail hI t v =
      sampleMean (fun i => if t ≤ v i then (1 : ℝ) else 0) := by
    simp [rawUpperTail, empCDF_eq_sum_div, sampleMean_eq_sum_div]
  simp_rw [hm]
  exact (expectation_sampleMean (ι := Fin I) (sum_toReal_eq_one p)
    (fun a => if t ≤ s a then (1 : ℝ) else 0)).trans (expectation_indicator _ _)

/-- For independent scores with common law `ν` and fixed threshold `t`, the raw tail differs
from `ν [t, ∞)` by more than `ε > 0` with probability at most `2 exp(-2 I ε²)`. The law may
have atoms. This bounds sampling error, not the rejection probability at a random threshold. -/
theorem rawUpperTail_deviation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hI : 0 < I) {X : Fin I → Ω → ℝ} (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hlaw : ∀ i, HasLaw (X i) ν μ) (hi : iIndepFun X μ)
    (t ε : ℝ) (hε : 0 < ε) :
    μ {ω | ε < |rawUpperTail hI t (fun i => X i ω) - (ν (Set.Ici t)).toReal|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * (I : ℝ) * ε ^ 2)) := by
  have hn : HasLaw (Neg.neg : ℝ → ℝ) (ν.map Neg.neg) ν := ⟨measurable_neg.aemeasurable, rfl⟩
  have htail : (ν.map Neg.neg) (Set.Iic (-t)) = ν (Set.Ici t) := by
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x
    simp
  simpa only [rawUpperTail, htail] using
    (abs_empCDF_sub_le hI (X := fun i ω => -X i ω) (ν.map Neg.neg)
      (fun i => hn.comp (hlaw i)) (hi.comp (fun _ a => -a) fun _ => measurable_neg) (-t) ε hε)

end MathlibExt.Probability.Statistics.RefittedCorrelation
