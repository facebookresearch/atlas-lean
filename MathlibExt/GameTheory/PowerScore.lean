/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.ProperScoring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Power scores for finite probability reports

The raw reward and its affine normalization have different limits at exponent one. A zero
reported probability is not assigned a finite limiting log reward.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 16.5, p. 298, asks for propriety of the power
score above exponent one and the normalized logarithmic limit. Definition 16.3.3, p. 294, uses
strictly positive reports. Strictness and the power-specific regret on the closed simplex,
including the zero-mass limit, are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.PowerScore

open ProperScoring Regret Filter Set
open scoped Topology

variable {X : Type*} [Fintype X]

/-- **Power score for a finite forecast.**
For a report $q$ of nonnegative outcome probabilities summing to one, reward observed outcome
$i$ by $\alpha q_i^{\alpha-1}-(\alpha-1)\sum_j q_j^\alpha$. The power family here has real
exponent $\alpha>1$, so positive powers of zero are zero at boundary reports. The expression
is defined algebraically outside this domain without asserting propriety there.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 16.5(a), p. 298, gives this formula and asks for propriety when
$\alpha>1$ in the open-simplex setting of Definition 16.3.3, p. 294. We extend the formula
to zero coordinates here. -/
noncomputable def score (a : ℝ) : ScoringRule X :=
  fun q i => a * q i ^ (a - 1) - (a - 1) * ∑ j, q j ^ a

private theorem attach (a t : ℝ) (ha : 1 < a) (ht : 0 ≤ t) : t * t ^ (a - 1) = t ^ a := by
  rcases ht.eq_or_lt with h | h
  · subst t; rw [zero_mul, Real.zero_rpow (by linarith)]
  · rw [mul_comm, ← Real.rpow_add_one h.ne', sub_add_cancel]

private theorem strict_gap {a x y : ℝ} (ha : 1 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) :
    0 < x ^ a - y ^ a - a * y ^ (a - 1) * (x - y) := by
  have hd := Real.hasDerivAt_rpow_const (x := y) (p := a) (Or.inr ha.le)
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := (strictConvexOn_rpow ha).slope_lt_of_hasDerivAt hx hy h hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h)] at hs; linarith
  · have hs := (strictConvexOn_rpow ha).lt_slope_of_hasDerivAt hy hx h hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h)] at hs; linarith

private theorem gap_nonneg {a x y : ℝ} (ha : 1 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x ^ a - y ^ a - a * y ^ (a - 1) * (x - y) := by
  by_cases h : x = y
  · simp [h]
  · exact (strict_gap ha hx hy h).le

private theorem expected (a : ℝ) (p q : X → ℝ) (hp : IsSimplex p) :
    expectedScore X (score a) p q = a * ∑ i, p i * q i ^ (a - 1) - (a - 1) * ∑ i, q i ^ a := by
  unfold expectedScore score
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ((isSimplex_iff p).mp hp).2, one_mul, Finset.mul_sum]
  apply congrArg₂ (· - ·) _ rfl
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

/-- **Truthful power-score return and its exact regret.**
For a real exponent $a>1$ and finite probability distributions $p,q$, take expectation under
$p$. The truthful report earns $\sum_i p_i^a$. The loss from reporting $q$ is the sum of the
coordinate tangent gaps $p_i^a-q_i^a-aq_i^{a-1}(p_i-q_i)$, the Bregman divergence generated
by the power sum at report $q$. These formulas include zero coordinates in either distribution.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 16.5(a), p. 298, asks for propriety. The proof of Theorem 16.3.5,
p. 295, expresses general expected scores using a subgradient. The specialization to the power
sum and this explicit regret on the closed simplex are proved here. -/
theorem regret_identity {a : ℝ} (ha : 1 < a) (p q : X → ℝ) (hp : IsSimplex p) (hq : IsSimplex q) :
    expectedScore X (score a) p p = ∑ i, p i ^ a ∧
    expectedScore X (score a) p p - expectedScore X (score a) p q =
      ∑ i, (p i ^ a - q i ^ a - a * q i ^ (a - 1) * (p i - q i)) := by
  have truth : expectedScore X (score a) p p = ∑ i, p i ^ a := by
    rw [expected _ _ _ hp]; simp_rw [attach a _ ha ((isSimplex_iff _).mp hp |>.1 _)]; ring
  refine ⟨truth, ?_⟩; rw [truth, expected _ _ _ hp]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  linear_combination -a * attach a (q i) ha ((isSimplex_iff _).mp hq |>.1 i)

/-- **Strict propriety of every power score above exponent one.**
On a finite outcome set, a forecaster with probability distribution $p$ maximizes its expected
power score with exponent $a>1$ uniquely by reporting $p$. The alternatives are all probability
reports, not just strictly positive ones, and any report differing in at least one coordinate
gives a strictly smaller expected return. If there is no distribution the condition is vacuous.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 16.5(a), p. 298, asks for propriety for every real $a>1$;
Remark 16.3.6, p. 295, gives a strict-convexity criterion. Strict propriety for this whole
power family, including reports on the boundary, is proved here. -/
theorem strictlyProper {a : ℝ} (ha : 1 < a) : IsStrictlyProper X (score a) := by
  have coord (p q : X → ℝ) (hp : IsSimplex p) (hq : IsSimplex q) (i : X) :=
    gap_nonneg ha (((isSimplex_iff _).mp hp).1 i) (((isSimplex_iff _).mp hq).1 i)
  constructor
  · intro p q hp hq
    have hr := (regret_identity ha p q hp hq).2
    linarith only [hr, Finset.sum_nonneg (s := Finset.univ) (fun i _ => coord p q hp hq i)]
  · intro p q hp hq eq
    have hr := (regret_identity ha p q hp hq).2; rw [eq, sub_self] at hr
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => coord p q hp hq i)).mp hr.symm
    funext i; by_contra hn
    exact (strict_gap ha (((isSimplex_iff _).mp hp).1 i) (((isSimplex_iff _).mp hq).1 i)
      (Ne.symm hn)).ne' (he i (Finset.mem_univ i))

/-- **Exponent two in the quadratic reward convention.**
For any finite report $q$ and observed outcome $i$, the unnormalized exponent-two power score
is $2q_i-\sum_j q_j^2$. This equals twice the library's quadratic rule, which uses coefficient
one on the observed probability. No positivity assumption is needed for the polynomial identity.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Corollary 16.3.7, p. 295, gives the stated quadratic convention; Exercise
16.5(b), p. 298, asks for interpolation. The equality with twice the library rule is proved here. -/
theorem at_two (q : X → ℝ) (i : X) : score 2 q i = 2 * quadraticRule X q i := by
  norm_num [score, quadraticRule, Real.rpow_two]; ring

/-- **Logarithmic normalization of the power score.**
For a finite distribution $q$, outcome $i$ and a real exponent $a>1$, subtract one from the
raw power score and divide by $a-1$. This transformation is common to every outcome and
report for the given exponent. Its formal value at $a=1$ is not used as the logarithmic rule.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 16.5(b), p. 298, specifies this normalization for its logarithmic
limit. The expression here is used on the open range of exponents from part (a). -/
noncomputable def normalized (a : ℝ) : ScoringRule X := fun q i => (score a q i - 1) / (a - 1)

private theorem expected_normalized (a : ℝ) (p q : X → ℝ) (hp : IsSimplex p) :
    expectedScore X (normalized a) p q = (expectedScore X (score a) p q - 1) / (a - 1) := by
  unfold expectedScore normalized
  simp only [mul_div_assoc', mul_sub, mul_one, ← Finset.sum_div, Finset.sum_sub_distrib,
    ((isSimplex_iff p).mp hp).2]

/-- **Normalization preserves strict propriety and scales power regret.**
For probability distributions $p,q$ on a finite outcome set and $a>1$, subtracting one from
all raw power rewards and dividing by $a-1$ leaves the truthful report as the unique maximizer
of expected reward. The expected loss from reporting $q$ instead of $p$ is the raw power-score
regret divided by $a-1$, also when either report has zero coordinates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 16.5, p. 298, asks for propriety of the raw score and gives the
affine normalization for the logarithmic limit. Strict propriety and exact regret scaling
for that normalization are proved here. -/
theorem normalized_regret {a : ℝ} (ha : 1 < a) :
    IsStrictlyProper X (normalized a) ∧ ∀ p q : X → ℝ, IsSimplex p →
      expectedScore X (normalized a) p p - expectedScore X (normalized a) p q =
        (expectedScore X (score a) p p - expectedScore X (score a) p q) / (a - 1) := by
  have den := sub_pos.mpr ha
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p q hp hq; rw [expected_normalized _ _ _ hp, expected_normalized _ _ _ hp]
    exact div_le_div_of_nonneg_right (sub_le_sub_right ((strictlyProper ha).1 p q hp hq) _) den.le
  · intro p q hp hq h; rw [expected_normalized _ _ _ hp, expected_normalized _ _ _ hp] at h
    exact (strictlyProper ha).2 p q hp hq (by field_simp at h; linarith)
  · intro p q hp; rw [expected_normalized _ _ _ hp, expected_normalized _ _ _ hp]; ring

private theorem powerSum_limit (q : X → ℝ) (hq : IsSimplex q) :
    Tendsto (fun a : ℝ => ∑ j, q j ^ a) (𝓝[>] 1) (𝓝 1) := by
  have h (j : X) : Tendsto (fun a : ℝ => q j ^ a) (𝓝[>] 1) (𝓝 (q j)) := by
    have id₁ : Tendsto id (𝓝[>] (1 : ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    have e := (Real.continuousAt_rpow (q j, (1 : ℝ)) (Or.inr zero_lt_one)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds id₁)
    simpa only [Function.comp_def, id_eq, Real.rpow_one] using e
  simpa only [((isSimplex_iff q).mp hq).2] using tendsto_finsetSum Finset.univ (fun j _ => h j)

/-- **The normalized score tends to the log reward at a positive reported coordinate.**
Let $q$ be any probability distribution on finitely many outcomes and $i$ an outcome with
$q_i>0$. As the exponent $a$ approaches one from above, the raw power score tends to one,
whereas the normalized score $(s_i^a(q)-1)/(a-1)$ tends to the natural logarithm of $q_i$.
Other outcomes may have zero probability. This is a pointwise limit for a fixed report.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 16.5(b), p. 298, asks for the normalized logarithmic limit; part
(a) specifies exponents above one. The one-sided proof for a positive observed coordinate,
allowing zeros elsewhere, and the unnormalized limit are given here. -/
theorem limit_at_positive (q : X → ℝ) (hq : IsSimplex q) (i : X) (hi : 0 < q i) :
    Tendsto (fun a : ℝ => score a q i) (𝓝[>] 1) (𝓝 1) ∧
    Tendsto (fun a : ℝ => normalized a q i) (𝓝[>] 1) (𝓝 (Real.log (q i))) := by
  let f := fun a : ℝ => a * (q i) ^ (a - 1)
  have hd : HasDerivAt f (1 + Real.log (q i)) 1 := by
    have h := (hasDerivAt_id (1 : ℝ)).mul
      (HasDerivAt.const_rpow hi ((hasDerivAt_id (1 : ℝ)).sub_const 1))
    simpa [f, Pi.mul_def] using h
  have hb := powerSum_limit q hq
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (slope f 1) (𝓝[>] 1) (𝓝 (1 + Real.log (q i))) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))
  have h₁ : f 1 = 1 := by simp [f]
  constructor
  · have h := (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
      ((ha.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul hb)
    simpa only [score, f, h₁, sub_self, zero_mul, sub_zero, Pi.sub_apply, Pi.mul_apply] using h
  · have h := hs.sub hb
    have key (a : ℝ) (hgt : 1 < a) : slope f 1 a - ∑ j, q j ^ a = normalized a q i := by
      rw [slope_def_field, h₁]; simp only [normalized, score, f]; field_simp; ring
    have hlim : Tendsto (fun a => slope f 1 a - ∑ j, q j ^ a) (𝓝[>] 1) (𝓝 (Real.log (q i))) :=
      by simpa using h
    apply hlim.congr'; filter_upwards [self_mem_nhdsWithin] with a ha using key a ha

/-- **A zero reported probability has a negatively divergent normalized reward.**
Let $q$ be a finite probability distribution and suppose the realized outcome $i$ has $q_i=0$.
As $a$ decreases to one through $a>1$, its raw power score tends to zero, but
$(s_i^a(q)-1)/(a-1)$ tends to negative infinity. In particular the finite real convention
for the logarithm at zero is not the limit; finite-exponent scores are nevertheless real.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 16.5(b), p. 298, asks for the log limit. Definition 16.3.3 and
footnote 5, p. 294, use interior reports and note the negative infinite boundary log score.
The two one-sided limits for the power scores at a zero coordinate are proved here. -/
theorem limit_at_zero (q : X → ℝ) (hq : IsSimplex q) (i : X) (hi : q i = 0) :
    Tendsto (fun a : ℝ => score a q i) (𝓝[>] 1) (𝓝 0) ∧
    Tendsto (fun a : ℝ => normalized a q i) (𝓝[>] 1) atBot := by
  have hb := powerSum_limit q hq
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun a : ℝ => a - 1) (𝓝[>] 1) (𝓝 0) := by simpa using ha.sub_const 1
  have hd' : Tendsto (fun a : ℝ => a - 1) (𝓝[>] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd, by
      filter_upwards [self_mem_nhdsWithin] with a h using sub_pos.mpr h⟩
  have eq (a : ℝ) (ha : 1 < a) : score a q i = -((a - 1) * ∑ j, q j ^ a) := by
    simp [score, hi, Real.zero_rpow (sub_pos.mpr ha).ne']
  constructor
  · have h := (hd.mul hb).neg
    have hlim : Tendsto (fun a : ℝ => -((a - 1) * ∑ j, q j ^ a)) (𝓝[>] 1) (𝓝 0) := by simpa using h
    apply hlim.congr'; filter_upwards [self_mem_nhdsWithin] with a ha using (eq a ha).symm
  · have h := tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp hd')
    refine tendsto_atBot_mono' _ ?_ h
    filter_upwards [self_mem_nhdsWithin] with a ha
    change normalized a q i ≤ -(a - 1)⁻¹
    have hpos := sub_pos.mpr (show 1 < a from ha)
    rw [normalized, eq a ha, div_le_iff₀ hpos]; rw [neg_mul, inv_mul_cancel₀ hpos.ne']
    have hsum : 0 ≤ ∑ j, q j ^ a := Finset.sum_nonneg (fun j _ =>
      Real.rpow_nonneg (((isSimplex_iff q).mp hq).1 j) _)
    linarith only [mul_nonneg hpos.le hsum]

end MathlibExt.GameTheory.PowerScore
