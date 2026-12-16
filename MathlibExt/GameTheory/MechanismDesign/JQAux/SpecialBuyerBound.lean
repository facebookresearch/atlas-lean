/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQAux.HFunction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Two finite-dimensional bounds on the special buyer's mass

In the anonymous-pricing bound of Jin, Lu, Qi, Tang and Xiao, "Tight approximation ratio of
anonymous pricing", STOC 2019, arXiv:1811.00763, Lemmas 11 and 12 (Appendix C.4 and C.5) show
that the special buyer's mass `r₀` exceeds `1/√3` in a worst-case instance. After the reductions
on value laws, each proof ends in a contradiction about finitely many real numbers. This file
proves those two statements.

* `inv_sqrt_three_lt_of_critical` (the end of the proof of Lemma 11): let `β > 1` and `r₀ ≥ 0`,
  and let finitely many `Fᵢ > 0` and `fᵢ` satisfy
  - item (c): `∑ ln Fᵢ = ln (1 - 1/β) + ln (1 + r₀/β)`;
  - item (d): `∑ fᵢ / Fᵢ = 1/(β - 1) + 1/(β + r₀) - 2/β`;
  - inequality (27): `1 - Fᵢ ≤ (β - (1 + r₀)) fᵢ`.

  Then `r₀ > 1/√3`: these give `H(r₀, β) ≥ 0`, which `jqH_neg` rules out for `r₀ ≤ 1/√3`.
* `exists_one_lt_receipt_of_le_inv_sqrt_three` (a scalar form of a step of Lemma 12): if
  `0 ≤ r₀ ≤ 1/√3`, `aᵢ > 1 + r₀`, `rᵢ > 0` and `r₀ + ∑ rᵢ = 1`, then every sufficiently large
  price `p` exceeds every `aᵢ + rᵢ` and has `p (1 - p/(p + r₀) ∏ (1 - rᵢ/(p - aᵢ))) > 1`. The
  proof follows the source's function `G_AP(t)`, with `t = 1/p`: `G_AP(0) = G_AP'(0) = 0` and
  `G_AP''(0) > 0`.

Both theorems use real numbers satisfying the displayed hypotheses. They do not require those
numbers to arise from value laws, where the `Fᵢ` are distribution values and the `rᵢ` are
revenue-curve intercepts.
-/

namespace MathlibExt.GameTheory.MechanismDesign.JQAux

open Real Set Filter Topology

/-! ### Lemma 11 -/

/- Items (c), (d) and inequality (27) imply `H(r₀, β) ≥ 0`. -/
private theorem jqH_nonneg_of_critical {ι : Type*} [Fintype ι] {β r₀ : ℝ}
    {F f : ι → ℝ} (hF : ∀ i, 0 < F i)
    (hc : ∑ i, log (F i) = log (1 - 1 / β) + log (1 + r₀ / β))
    (hd : ∑ i, f i / F i = 1 / (β - 1) + 1 / (β + r₀) - 2 / β)
    (h27 : ∀ i, 1 - F i ≤ (β - (1 + r₀)) * f i) : 0 ≤ jqH r₀ β := by
  have hlog : ∀ i, -((β - (1 + r₀)) * (f i / F i)) ≤ log (F i) := by
    intro i
    have h1 := one_sub_inv_le_log_of_pos (hF i)
    have h2 : (1 - F i) / F i ≤ (β - (1 + r₀)) * f i / F i :=
      div_le_div_of_nonneg_right (h27 i) (hF i).le
    have e : 1 - (F i)⁻¹ = -((1 - F i) / F i) := by field_simp [(hF i).ne']; ring
    rw [mul_div_assoc] at h2
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlog i
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hd, hc] at hsum
  unfold jqH
  linarith

/-- Let `β > 1` and `r₀ ≥ 0`. If finitely many `F i > 0` and `f i` satisfy
`∑ ln (F i) = ln (1 - 1/β) + ln (1 + r₀/β)`, `∑ f i / F i = 1/(β - 1) + 1/(β + r₀) - 2/β` and
`1 - F i ≤ (β - (1 + r₀)) f i` for every `i`, then `1/√3 < r₀`. These are items (c) and (d) and
inequality (27) in the proof of Lemma 11 of Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763
(Appendix C.4), which ends in this contradiction. There they hold at the finite tight price `β`
of a critical instance, summed over the bidders with `Fᵢ(β) < 1`, with `F i = Fᵢ(β)` a
distribution value and `f i = fᵢ(β⁺)` a right density. The scalar hypotheses also hold for
`β = 8`, `r₀ = 2`, `F = 35/32`, `f = -1/128`. -/
theorem inv_sqrt_three_lt_of_critical {ι : Type*} [Fintype ι] {β r₀ : ℝ} (hβ : 1 < β)
    (hr₀ : 0 ≤ r₀) {F f : ι → ℝ} (hF : ∀ i, 0 < F i)
    (hc : ∑ i, log (F i) = log (1 - 1 / β) + log (1 + r₀ / β))
    (hd : ∑ i, f i / F i = 1 / (β - 1) + 1 / (β + r₀) - 2 / β)
    (h27 : ∀ i, 1 - F i ≤ (β - (1 + r₀)) * f i) : 1 / √3 < r₀ := by
  by_contra h
  exact absurd (jqH_nonneg_of_critical hF hc hd h27) (not_le.2 (jqH_neg ⟨hr₀, not_lt.1 h⟩ hβ))

/-! ### Lemma 12 -/

section Gap

variable {ι : Type*} [Fintype ι] (r₀ : ℝ) (a r : ι → ℝ)

/- `GAP(t) = ln (1 - t) + ln (1 + r₀ t) + ∑ [ln (1 - aᵢ t) - ln (1 - (aᵢ + rᵢ) t)]`. -/
private noncomputable def gap (t : ℝ) : ℝ :=
  log (1 - t) + log (1 + r₀ * t) + ∑ i, (log (1 - a i * t) - log (1 - (a i + r i) * t))

/- `GAP'(t)`. -/
private noncomputable def gap' (t : ℝ) : ℝ :=
  -1 / (1 - t) + r₀ / (1 + r₀ * t) +
    ∑ i, (-a i / (1 - a i * t) + (a i + r i) / (1 - (a i + r i) * t))

/- `GAP''(t)`. -/
private noncomputable def gap'' (t : ℝ) : ℝ :=
  -1 / (1 - t) ^ 2 - r₀ ^ 2 / (1 + r₀ * t) ^ 2 +
    ∑ i, (-(a i) ^ 2 / (1 - a i * t) ^ 2 + (a i + r i) ^ 2 / (1 - (a i + r i) * t) ^ 2)

end Gap

/- Derivatives of the logarithmic and reciprocal pieces. -/
private theorem hasDerivAt_log_add {c t : ℝ} (h : 0 < 1 + c * t) :
    HasDerivAt (fun x => log (1 + c * x)) (c / (1 + c * t)) t := by
  have := (((hasDerivAt_id' t).const_mul c).const_add 1).log h.ne'
  simpa using this

private theorem hasDerivAt_log_sub {c t : ℝ} (h : 0 < 1 - c * t) :
    HasDerivAt (fun x => log (1 - c * x)) (-c / (1 - c * t)) t := by
  have := (((hasDerivAt_id' t).const_mul c).const_sub 1).log h.ne'
  convert this using 1
  ring

private theorem hasDerivAt_log_one_sub {t : ℝ} (h : 0 < 1 - t) :
    HasDerivAt (fun x => log (1 - x)) (-1 / (1 - t)) t := by
  have := ((hasDerivAt_id' t).const_sub 1).log h.ne'
  convert this using 1

private theorem hasDerivAt_div_add {c t : ℝ} (h : 0 < 1 + c * t) :
    HasDerivAt (fun x => c / (1 + c * x)) (-c ^ 2 / (1 + c * t) ^ 2) t := by
  have := (hasDerivAt_const t c).div (((hasDerivAt_id' t).const_mul c).const_add 1) h.ne'
  convert this using 1
  ring

private theorem hasDerivAt_div_sub {c d t : ℝ} (h : 0 < 1 - c * t) :
    HasDerivAt (fun x => d / (1 - c * x)) (d * c / (1 - c * t) ^ 2) t := by
  have := (hasDerivAt_const t d).div (((hasDerivAt_id' t).const_mul c).const_sub 1) h.ne'
  convert this using 1
  ring

section GapFacts

variable {ι : Type*} [Fintype ι] {r₀ : ℝ} {a r : ι → ℝ}

/- The common domain `0 ≤ t ≤ 1/(2K)` with `K = 1 + r₀ + ∑ (aᵢ + rᵢ)`. -/
private theorem pos_of_small (hr₀ : 0 ≤ r₀) (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 ≤ r i) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t * (1 + r₀ + ∑ i, (a i + r i)) ≤ 1 / 2) :
    0 < 1 - t ∧ 0 < 1 + r₀ * t ∧ (∀ i, 0 < 1 - a i * t) ∧ (∀ i, 0 < 1 - (a i + r i) * t) := by
  have hK : ∀ i, a i + r i ≤ ∑ j, (a j + r j) := fun i =>
    Finset.single_le_sum (f := fun j => a j + r j) (fun j _ => add_nonneg (ha j) (hr j))
      (Finset.mem_univ i)
  have hsum0 : 0 ≤ ∑ j, (a j + r j) := Finset.sum_nonneg fun j _ => add_nonneg (ha j) (hr j)
  refine ⟨by nlinarith, by positivity, fun i => ?_, fun i => ?_⟩
  · have := hK i; nlinarith [hr i, mul_nonneg ht0 (hr i)]
  · have := hK i; nlinarith

private theorem gap_zero : gap r₀ a r 0 = 0 := by simp [gap]

private theorem gap'_zero (hsum : r₀ + ∑ i, r i = 1) : gap' r₀ a r 0 = 0 := by
  simp only [gap', mul_zero, sub_zero, add_zero, div_one]
  rw [Finset.sum_congr rfl fun i _ => show -a i + (a i + r i) = r i by ring]
  linarith

private theorem gap''_zero_pos (hr₀ : r₀ ∈ Icc 0 (1 / √3)) (ha : ∀ i, 1 + r₀ < a i)
    (hr : ∀ i, 0 < r i)
    (hsum : r₀ + ∑ i, r i = 1) : 0 < gap'' r₀ a r 0 := by
  simp only [gap'', mul_zero, sub_zero, add_zero, one_pow, div_one]
  have hS2 : (1 / √3) ^ 2 = 1 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hS1 : 1 / √3 < 1 := by
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h0 : 0 < √3 := by positivity
    rw [div_lt_one h0]; nlinarith
  have hr1 : r₀ < 1 := lt_of_le_of_lt hr₀.2 hS1
  have hpos : 0 < ∑ i, r i := by linarith
  -- each term `≥ 2 (1 + r₀) rᵢ`, strictly when `rᵢ > 0`
  have hterm : ∀ i, 2 * (1 + r₀) * r i ≤ -(a i) ^ 2 + (a i + r i) ^ 2 := by
    intro i
    nlinarith [ha i, hr i, sq_nonneg (r i), mul_le_mul_of_nonneg_right (ha i).le (hr i).le]
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨i₀, hi₀⟩ := hne
  have hstrict : ∑ i, 2 * (1 + r₀) * r i < ∑ i, (-(a i) ^ 2 + (a i + r i) ^ 2) :=
    Finset.sum_lt_sum (fun i _ => hterm i)
      ⟨i₀, hi₀, by nlinarith [ha i₀, hr i₀, sq_nonneg (r i₀)]⟩
  rw [← Finset.mul_sum] at hstrict
  have hr₀sq : r₀ ^ 2 ≤ 1 / 3 := by
    nlinarith [hr₀.1, hr₀.2, show (0 : ℝ) < 1 / √3 by positivity]
  have : 2 * (1 + r₀) * ∑ i, r i = 2 * (1 + r₀) * (1 - r₀) := by
    rw [show ∑ i, r i = 1 - r₀ by linarith]
  nlinarith

end GapFacts

section GapDeriv

variable {ι : Type*} [Fintype ι] {r₀ : ℝ} {a r : ι → ℝ}

private theorem hasDerivAt_gap {t : ℝ} (h1 : 0 < 1 - t) (h2 : 0 < 1 + r₀ * t)
    (h3 : ∀ i, 0 < 1 - a i * t) (h4 : ∀ i, 0 < 1 - (a i + r i) * t) :
    HasDerivAt (gap r₀ a r) (gap' r₀ a r t) t := by
  have d3 : ∀ i ∈ (Finset.univ : Finset ι), HasDerivAt
      (fun x => log (1 - a i * x) - log (1 - (a i + r i) * x))
      (-a i / (1 - a i * t) + (a i + r i) / (1 - (a i + r i) * t)) t := by
    intro i _
    convert (hasDerivAt_log_sub (h3 i)).fun_sub (hasDerivAt_log_sub (h4 i)) using 1
    ring
  have := ((hasDerivAt_log_one_sub h1).fun_add (hasDerivAt_log_add h2)).fun_add
    (HasDerivAt.fun_sum d3)
  exact this

private theorem hasDerivAt_gap' {t : ℝ} (h1 : 0 < 1 - t) (h2 : 0 < 1 + r₀ * t)
    (h3 : ∀ i, 0 < 1 - a i * t) (h4 : ∀ i, 0 < 1 - (a i + r i) * t) :
    HasDerivAt (gap' r₀ a r) (gap'' r₀ a r t) t := by
  have e1 : ∀ x : ℝ, 1 - x = 1 - 1 * x := fun x => by ring
  have d1 : HasDerivAt (fun x : ℝ => -1 / (1 - x)) (-1 / (1 - t) ^ 2) t := by
    have := hasDerivAt_div_sub (c := 1) (d := -1) (t := t) (by rw [← e1]; exact h1)
    convert this using 1
    · funext x; rw [← e1]
    · rw [← e1]; ring
  have d3 : ∀ i ∈ (Finset.univ : Finset ι), HasDerivAt
      (fun x => -a i / (1 - a i * x) + (a i + r i) / (1 - (a i + r i) * x))
      (-(a i) ^ 2 / (1 - a i * t) ^ 2 + (a i + r i) ^ 2 / (1 - (a i + r i) * t) ^ 2) t := by
    intro i _
    convert (hasDerivAt_div_sub (d := -a i) (h3 i)).fun_add
      (hasDerivAt_div_sub (d := a i + r i) (h4 i)) using 1
    ring
  have := (d1.fun_add (hasDerivAt_div_add h2)).fun_add (HasDerivAt.fun_sum d3)
  unfold gap' gap''
  convert this using 1
  ring

end GapDeriv

section GapPos

variable {ι : Type*} [Fintype ι] {r₀ : ℝ} {a r : ι → ℝ}

/- `GAP(t) > 0` for small `t > 0`. -/
private theorem exists_gap_pos (hr₀ : r₀ ∈ Icc 0 (1 / √3)) (ha : ∀ i, 1 + r₀ < a i)
    (hr : ∀ i, 0 < r i)
    (hsum : r₀ + ∑ i, r i = 1) :
    ∃ δ > 0, ∀ t ∈ Set.Ioc 0 δ, 0 < gap r₀ a r t ∧ 0 < 1 - t ∧ 0 < 1 + r₀ * t ∧
      (∀ i, 0 < 1 - a i * t) ∧ (∀ i, 0 < 1 - (a i + r i) * t) := by
  have ha0 : ∀ i, 0 ≤ a i := fun i => by linarith [ha i, hr₀.1]
  have hr0 : ∀ i, 0 ≤ r i := fun i => (hr i).le
  set K := 1 + r₀ + ∑ i, (a i + r i) with hK
  have hKpos : 0 < K := by
    have : 0 ≤ ∑ i, (a i + r i) := Finset.sum_nonneg fun i _ => add_nonneg (ha0 i) (hr0 i)
    linarith [hr₀.1]
  set δ₀ := 1 / (2 * K)
  have hδ₀ : 0 < δ₀ := by positivity
  have hdom : ∀ t ∈ Icc 0 δ₀, 0 < 1 - t ∧ 0 < 1 + r₀ * t ∧ (∀ i, 0 < 1 - a i * t) ∧
      (∀ i, 0 < 1 - (a i + r i) * t) := fun t ht =>
    pos_of_small hr₀.1 ha0 hr0 ht.1 (by
      have := ht.2
      rw [le_div_iff₀ (by positivity)] at this
      linarith)
  -- `GAP''` is continuous at `0` and positive there
  have hcont : ContinuousAt (gap'' r₀ a r) 0 := by
    have h0 := hdom 0 ⟨le_rfl, hδ₀.le⟩
    unfold gap''
    refine ContinuousAt.add (ContinuousAt.sub ?_ ?_) ?_
    · exact continuousAt_const.div (by fun_prop) (by simp)
    · exact continuousAt_const.div (by fun_prop) (by simp)
    · exact tendsto_finsetSum _ fun i _ => ContinuousAt.add
        (continuousAt_const.div (by fun_prop) (by simp))
        (continuousAt_const.div (by fun_prop) (by simp))
  have hpos0 := gap''_zero_pos hr₀ ha hr hsum
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hpos0))
  set δ := min δ₀ (ε / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hε)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  have hsub : Icc 0 δ ⊆ Icc 0 δ₀ := Icc_subset_Icc_right (min_le_left _ _)
  have h2pos : ∀ t ∈ Icc 0 δ, 0 < gap'' r₀ a r t := fun t ht => hball (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
  -- `GAP'` strictly increasing on `[0, δ]`, so positive on `(0, δ]`
  have hmono' : StrictMonoOn (gap' r₀ a r) (Icc 0 δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 δ) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨h1, h2, h3, h4⟩ := hdom t (hsub ht)
      exact (hasDerivAt_gap' h1 h2 h3 h4).continuousAt.continuousWithinAt
    · rw [interior_Icc] at ht
      obtain ⟨h1, h2, h3, h4⟩ := hdom t (hsub (Ioo_subset_Icc_self ht))
      rw [(hasDerivAt_gap' h1 h2 h3 h4).deriv]
      exact h2pos t (Ioo_subset_Icc_self ht)
  have hg' : ∀ t ∈ Set.Ioc 0 δ, 0 < gap' r₀ a r t := fun t ht => by
    have := hmono' ⟨le_rfl, hδ.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
    rwa [gap'_zero hsum] at this
  have hmono : StrictMonoOn (gap r₀ a r) (Icc 0 δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 δ) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨h1, h2, h3, h4⟩ := hdom t (hsub ht)
      exact (hasDerivAt_gap h1 h2 h3 h4).continuousAt.continuousWithinAt
    · rw [interior_Icc] at ht
      obtain ⟨h1, h2, h3, h4⟩ := hdom t (hsub (Ioo_subset_Icc_self ht))
      rw [(hasDerivAt_gap h1 h2 h3 h4).deriv]
      exact hg' t ⟨ht.1, ht.2.le⟩
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have := hmono ⟨le_rfl, hδ.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
  rw [gap_zero] at this
  exact ⟨this, hdom t (hsub ⟨ht.1.le, ht.2⟩)⟩

/-- If `0 ≤ r₀ ≤ 1/√3`, `a i > 1 + r₀`, `r i > 0` and `r₀ + ∑ r i = 1`, then there is `P > 0`
such that every price `p ≥ P` exceeds every `a i + r i` and has
`1 < p (1 - p/(p + r₀) ∏ (1 - r i / (p - a i)))`. This generalizes a step in the proof of
Lemma 12 of Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763 (Appendix C.5). There `r i` are the
positive revenue-curve intercepts `rᵢ(0)`, the slopes satisfy `1 + r₀(0) < a i < ∂₊rᵢ(0)`,
and the displayed expression bounds revenue from posting `p` from below for sufficiently large
`p`. The scalar theorem requires no revenue curves and no upper slope bound. -/
theorem exists_one_lt_receipt_of_le_inv_sqrt_three (hr₀ : r₀ ∈ Icc 0 (1 / √3))
    (ha : ∀ i, 1 + r₀ < a i) (hr : ∀ i, 0 < r i)
    (hsum : r₀ + ∑ i, r i = 1) :
    ∃ P > 0, ∀ p ≥ P, (∀ i, a i + r i < p) ∧
      1 < p * (1 - p / (p + r₀) * ∏ i, (1 - r i / (p - a i))) := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap_pos hr₀ ha hr hsum
  refine ⟨1 / δ, by positivity, fun p hp => ?_⟩
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  set t := 1 / p with htdef
  have ht : t ∈ Set.Ioc 0 δ := ⟨by positivity, by
    rw [htdef, div_le_iff₀ hp0]; rw [ge_iff_le, div_le_iff₀ hδ] at hp; linarith⟩
  obtain ⟨hG, h1, h2, h3, h4⟩ := hgap t ht
  have hpt : p * t = 1 := by rw [htdef]; field_simp
  have hlt : ∀ i, a i + r i < p := fun i => by
    have := h4 i
    have : (a i + r i) * t < 1 := by linarith
    have := mul_lt_mul_of_pos_right this hp0
    nlinarith
  refine ⟨hlt, ?_⟩
  -- factors in terms of `t`
  have hfac : ∀ i, 1 - r i / (p - a i) = (1 - (a i + r i) * t) / (1 - a i * t) := by
    intro i
    have hpa : p - a i ≠ 0 := by linarith [hlt i, hr i]
    have hat : 1 - a i * t ≠ 0 := (h3 i).ne'
    rw [htdef]; field_simp; ring
  have hp0' : p / (p + r₀) = 1 / (1 + r₀ * t) := by
    have : p + r₀ ≠ 0 := by linarith [hr₀.1]
    rw [htdef]; field_simp
  simp only [hfac, hp0']
  set Pr := ∏ i, ((1 - (a i + r i) * t) / (1 - a i * t)) with hPr
  have hPrpos : 0 < Pr := Finset.prod_pos fun i _ => div_pos (h4 i) (h3 i)
  -- `GAP(t) > 0` means `Pr < (1 - t)(1 + r₀ t)`
  have hlogPr : log Pr = ∑ i, (log (1 - (a i + r i) * t) - log (1 - a i * t)) := by
    rw [hPr, Real.log_prod (fun i _ => (div_pos (h4 i) (h3 i)).ne')]
    exact Finset.sum_congr rfl fun i _ => Real.log_div (h4 i).ne' (h3 i).ne'
  have hG' : log Pr < log ((1 - t) * (1 + r₀ * t)) := by
    rw [Real.log_mul h1.ne' h2.ne', hlogPr]
    unfold gap at hG
    have : ∑ i, (log (1 - (a i + r i) * t) - log (1 - a i * t)) =
        -∑ i, (log (1 - a i * t) - log (1 - (a i + r i) * t)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; linarith
  have hPrlt : Pr < (1 - t) * (1 + r₀ * t) := (Real.log_lt_log_iff hPrpos (by positivity)).1 hG'
  have : 1 / (1 + r₀ * t) * Pr < 1 - t := by
    rw [one_div_mul_eq_div, div_lt_iff₀ h2]; linarith
  have : 1 < p * (1 - 1 / (1 + r₀ * t) * Pr) := by
    have := mul_lt_mul_of_pos_left (show t < 1 - 1 / (1 + r₀ * t) * Pr by linarith) hp0
    linarith
  exact this

end GapPos

end MathlibExt.GameTheory.MechanismDesign.JQAux
