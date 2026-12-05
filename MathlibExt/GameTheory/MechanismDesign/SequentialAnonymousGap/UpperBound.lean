/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Reduction
public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Facts

@[expose] public section

/-!
# The upper bound of Theorem 1: the optimization part

Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", SODA 2019
(pp. 209–228) and *SIAM J. Comput.* 49(5) (2020), pp. 927–958. The numbering below is that of
arXiv:1804.00480v2: Section 3.2, Lemmas 3 and 4 and the display after Lemma 4.

The source bounds the objective of its program (P3) for triangular buyers `TRI(vᵢ, qᵢ)` with
`v₁ > v₂ > ⋯ > vₙ ≥ 1` under the relaxed constraint (C3.2). Here the buyers form a list
`[(v₁, q₁), …, (vₘ, qₘ)]` with `vᵢ > 1` and `0 < qᵢ < 1`: `acc_add_mul_excess_le` assumes no
order, and `constraintsFrom_zero` needs only a nonincreasing one. `Theorem` combines this with
the reduction of Section 3.1.

The proof is one forward induction over the list. For a prefix of length `k`, `1 ≤ k ≤ m`, it
tracks three numbers:

* `W = ∑_{i ≤ k} log(1 + vᵢqᵢ/(1 - qᵢ))`, the left side of (C3.2);
* `acc = ∑_{i ≤ k} (vᵢ - 1) qᵢ ∏_{j < i} (1 - qⱼ)`, the excess formula in list order;
* `P = ∏_{i ≤ k} (1 - qᵢ)`, the probability that none of the first `k` buyers accepts.

Offering buyer `i` its own value `vᵢ` earns `vᵢ qᵢ ∏_{j < i} (1 - qⱼ)`, more than its term in
`acc` by `qᵢ ∏_{j < i} (1 - qⱼ)`, so `acc` is not the revenue collected. For the source's strictly
decreasing order the whole sum is the source's `E[(W_TRI - 1)₊]`, the expected virtual welfare
above the deterministic unit `1`. Without an ordering hypothesis the formula need not give
that welfare: the buyers `(2, 1/4)` and `(3, 1/4)` give `5/8` in this order and `11/16` in the
reverse one.

The invariant `GapInv W acc P` has two cases. Before any buyer it is `W = acc = 0` with `P ≤ 1`;
the empty prefix has no finite tight value (the source sets `v₀ = ∞`), and the induction starts
at `P = 1`. After a nonempty prefix there is `y > 1` with `R y = W`, the value at which (C3.2)
would be tight, and `acc ≤ Φ(y)`, `P ≤ e^{-Q(y)}`. `step_bound` adds one buyer: it adds
`(v - 1) q P` to `acc`, multiplies `P` by `1 - q`, and always ends in the second case. It is a
comparison for that one buyer, not the source's replacement of a whole instance: it uses the
inequality behind Lemma 3, `(v - 1) q ≤ (y' - 1) q̄` for the value `y' = R⁻¹(W + wgt (v, q))` and
the probability `q̄` with the same weight at `y'`, and the estimates of Lemma 4, which the source
states for instances that make (C3.2) tight (its (C3.3)). A nonempty prefix has `acc ≤ Φ(y)`.
The final excess is at most `C* - 2` even for an empty list (`acc_add_mul_excess_le`).

All statements are about real numbers and the formulas of `Basic` and `Reduction`.
-/

open MeasureTheory Set Filter Real Topology

namespace MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

/-- **The weight of a triangular buyer.** `wgt (v, q) = log(1 + vq / (1 - q))`, the term of the
buyer `TRI(v, q)` in constraint (C3.2). It is a total function of the pair, with `x / 0 = 0` and
`log x = log |x|` for `x ≠ 0`. On the reduced buyers it is the source's term; at `q = 1`
the division by zero makes it `log 1 = 0`, a convention, not a weight from the source. It is
positive for `v > 1` and `0 < q < 1` (`wgt_pos`).

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
SODA 2019 and SIAM J. Comput. 49 (2020); arXiv:1804.00480v2,
Section 3.2, constraint (C3.2). -/
noncomputable def wgt (a : ℝ × ℝ) : ℝ := log (1 + a.1 * a.2 / (1 - a.2))

/-- **Constraint (C3.2) along a list.** For a real `W` and a list `[a₁, …, aₘ]` with
`aᵢ = (vᵢ, qᵢ)`, `ConstraintsFrom W [a₁, …, aₘ]` says `W + wgt a₁ + ⋯ + wgt aₖ ≤ Rgap vₖ` for
every `k = 1, …, m`; it holds for the empty list. At `W = 0` with the source's reduced buyers
in decreasing order these are (C3.2). The definition here requires no order.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
SODA 2019 and SIAM J. Comput. 49 (2020); arXiv:1804.00480v2,
Section 3.2, constraint (C3.2). -/
def ConstraintsFrom : ℝ → List (ℝ × ℝ) → Prop
  | _, [] => True
  | W, a :: l => W + wgt a ≤ Rgap a.1 ∧ ConstraintsFrom (W + wgt a) l

/-- **The induction invariant.** For real numbers `W`, `acc` and `P`, `GapInv W acc P` holds when
either

* `W = 0`, `acc = 0` and `P ≤ 1` (before any buyer; there is no finite tight value), or
* there is `y > 1` with `Rgap y = W`, `acc ≤ Φ(y)` and `P ≤ e^{-Q(y)}`.

The cases are separate: at `W = 0` the second is impossible, since `Rgap y > 0` for `y > 1`. The
invariant bounds `P` only from above (`GapInv 0 0 (-2)` holds); `step_bound` assumes `P ≥ 0`
separately, and the induction starts at `P = 1`. In the induction `W` is the accumulated weight,
`acc` the excess formula `∑ (vᵢ - 1) qᵢ ∏_{j < i} (1 - qⱼ)` in list order, and `P` the
probability that no processed buyer has accepted.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
SODA 2019 and SIAM J. Comput. 49 (2020); arXiv:1804.00480v2,
Lemma 4 (Appendix C.5), whose induction starts from `v₀ = ∞`. -/
def GapInv (W acc P : ℝ) : Prop :=
  (W = 0 ∧ acc = 0 ∧ P ≤ 1) ∨
    ∃ y, 1 < y ∧ Rgap y = W ∧ acc ≤ potential y ∧ P ≤ exp (-Q y)

lemma alg_step {v q y c D E : ℝ} (hv : 1 < v) (hq0 : 0 < q) (hq1 : q < 1) (hvy : v ≤ y)
    (hc : c = v * q / (1 - q)) (hE : 0 < E) (hE' : E ≤ 1 + c / y) (hD : (1 - 1 / y) * c ≤ D) :
    (v - 1) * q ≤ D / E ∧ 1 - q ≤ 1 / E := by
  have hy : 0 < y := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hc0 : 0 < c := by rw [hc]; positivity
  have hqc : q = c / (v + c) := by
    rw [hc]; field_simp; ring
  have hyc : 0 < y + c := by linarith
  have hfrac : y / (y + c) ≤ 1 / E := by
    have : 1 + c / y = (y + c) / y := by field_simp
    rw [this] at hE'
    rw [div_le_div_iff₀ hyc hE]
    rw [le_div_iff₀ hy] at hE'
    linarith
  have hfrac0 : 0 ≤ y / (y + c) := div_nonneg hy.le hyc.le
  constructor
  · have h1 : (v - 1) * q ≤ (y - 1) * c / (y + c) := by
      rw [hqc, mul_div_assoc', div_le_div_iff₀ (by linarith) hyc]
      nlinarith [mul_nonneg hc0.le (mul_nonneg (sub_nonneg.2 hvy) (by linarith : 0 ≤ c + 1))]
    have h2 : (y - 1) * c / (y + c) = (1 - 1 / y) * c * (y / (y + c)) := by
      field_simp
    have h3 : 0 ≤ (1 - 1 / y) * c := by
      apply mul_nonneg _ hc0.le
      rw [sub_nonneg, div_le_one hy]; linarith
    calc (v - 1) * q ≤ (1 - 1 / y) * c * (y / (y + c)) := h2 ▸ h1
      _ ≤ D * (1 / E) := mul_le_mul hD hfrac hfrac0 (h3.trans hD)
      _ = D / E := by ring
  · calc 1 - q = v / (v + c) := by rw [hqc]; field_simp; ring
      _ ≤ y / (y + c) := by
        rw [div_le_div_iff₀ (by linarith) hyc]; nlinarith
      _ ≤ 1 / E := hfrac

lemma wgt_pos {a : ℝ × ℝ} (h1 : 1 < a.1) (h2 : 0 < a.2) (h3 : a.2 < 1) : 0 < wgt a := by
  unfold wgt
  apply Real.log_pos
  have : 0 < a.1 * a.2 / (1 - a.2) := div_pos (by positivity) (by linarith)
  linarith

lemma exp_wgt {a : ℝ × ℝ} (h1 : 1 < a.1) (h2 : 0 < a.2) (h3 : a.2 < 1) :
    exp (wgt a) - 1 = a.1 * a.2 / (1 - a.2) := by
  unfold wgt
  have : 0 < a.1 * a.2 / (1 - a.2) := div_pos (by positivity) (by linarith)
  rw [exp_log (by linarith)]
  ring

/-- **One buyer of the induction.** Let `GapInv W acc P` hold with `P ≥ 0` and `W ≥ 0`, and let
`a = (v, q)` have `v > 1`, `0 < q < 1` and satisfy (C3.2) at this buyer: `W + wgt a ≤ Rgap v`.
Then `GapInv (W + wgt a) (acc + (v - 1) q P) (P (1 - q))`, always in the case with `y > 1`.

The accumulator grows by the excess `(v - 1) q P`; offering `v` earns `v q P`. The step compares
this one buyer with the buyer of the same weight at the tight value `y' = R⁻¹(W + wgt a)`, the
inequality behind the source's Lemma 3, and then applies the estimates of Lemma 4: from the
initial case the limits at `y → ∞` (`fact_two_top`, `fact_three_top`, `base_le_potential`),
otherwise Facts 2 and 3 between the old and the new tight value (`fact_two`, `fact_three`,
`step_le_potential`). It does not build the source's modified instance, and the source states
Lemma 4 for instances that make (C3.2) tight, its (C3.3).

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
SODA 2019 and SIAM J. Comput. 49 (2020); arXiv:1804.00480v2,
Lemma 3 (Appendix C.4) and Lemma 4 (Appendix C.5). -/
theorem step_bound {W acc P : ℝ} (hI : GapInv W acc P) (hP : 0 ≤ P) (hW : 0 ≤ W)
    {a : ℝ × ℝ} (h1 : 1 < a.1) (h2 : 0 < a.2) (h3 : a.2 < 1) (hC : W + wgt a ≤ Rgap a.1) :
    GapInv (W + wgt a) (acc + (a.1 - 1) * a.2 * P) (P * (1 - a.2)) := by
  have hw := wgt_pos h1 h2 h3
  obtain ⟨y', hy', hRy'⟩ := exists_Rgap_eq (show 0 < W + wgt a by linarith)
  have hvy : a.1 ≤ y' := by
    by_contra h
    push Not at h
    have := strictAntiOn_Rgap (mem_Ioi.2 hy') (mem_Ioi.2 h1) h
    linarith
  set c := a.1 * a.2 / (1 - a.2) with hc
  have hc0 : 0 < c := div_pos (by positivity) (by linarith)
  have hterm0 : 0 ≤ (a.1 - 1) * a.2 := mul_nonneg (by linarith) h2.le
  right
  refine ⟨y', hy', hRy', ?_⟩
  rcases hI with ⟨rfl, rfl, hP1⟩ | ⟨y, hy, hRy, hacc, hPy⟩
  · -- the first buyer
    rw [zero_add] at hRy'
    have hexp : exp (Rgap y') - 1 = c := by rw [hRy', exp_wgt h1 h2 h3]
    have hF2 := fact_two_top hy'
    have hF3 := fact_three_top hy'
    rw [hexp] at hF2 hF3
    have hE : exp (Q y') ≤ 1 + c / y' := by linarith
    obtain ⟨hA, hB⟩ := alg_step h1 h2 h3 hvy hc (exp_pos _) hE hF2
    have hbase := base_le_potential hy'
    rw [exp_neg, ← div_eq_inv_mul] at hbase
    rw [exp_neg, ← one_div]
    constructor
    · calc 0 + (a.1 - 1) * a.2 * P ≤ (a.1 - 1) * a.2 * 1 := by
            rw [zero_add]; exact mul_le_mul_of_nonneg_left hP1 hterm0
        _ ≤ (Rgap y' - Q y') / exp (Q y') := by rw [mul_one]; exact hA
        _ ≤ potential y' := hbase
    · calc P * (1 - a.2) ≤ 1 * (1 - a.2) := mul_le_mul_of_nonneg_right hP1 (by linarith)
        _ ≤ 1 / exp (Q y') := by rw [one_mul]; exact hB
  · -- a later buyer
    have hyy : y' ≤ y := by
      by_contra h
      push Not at h
      have := strictAntiOn_Rgap (mem_Ioi.2 hy) (mem_Ioi.2 hy') h
      linarith
    have hdiff : Rgap y' - Rgap y = wgt a := by linarith
    have hexp : exp (Rgap y' - Rgap y) - 1 = c := by rw [hdiff, exp_wgt h1 h2 h3]
    have hF2 := fact_two hy' hyy
    have hF3 := fact_three hy' hyy
    rw [hexp] at hF2 hF3
    have hE : exp (Q y' - Q y) ≤ 1 + c / y' := by linarith
    obtain ⟨hA, hB⟩ := alg_step h1 h2 h3 hvy hc (exp_pos _) hE hF2
    have hstep := step_le_potential hy' hyy
    have hsplit : exp (-Q y') = exp (-Q y) / exp (Q y' - Q y) := by
      rw [← exp_sub]; ring_nf
    constructor
    · have : (a.1 - 1) * a.2 * P ≤
          (Rgap y' - Rgap y - (Q y' - Q y)) / exp (Q y' - Q y) * exp (-Q y) :=
        mul_le_mul hA hPy hP (hterm0.trans hA)
      have e : (Rgap y' - Rgap y - (Q y' - Q y)) / exp (Q y' - Q y) * exp (-Q y)
          = exp (-Q y') * (Rgap y' - Rgap y - (Q y' - Q y)) := by
        rw [hsplit]; ring
      linarith
    · calc P * (1 - a.2) ≤ exp (-Q y) * (1 / exp (Q y' - Q y)) :=
            mul_le_mul hPy hB (by linarith) (exp_pos _).le
        _ = exp (-Q y') := by rw [hsplit]; ring

/-- **The excess is at most `C* - 2`.** Let `l` be a list of pairs `(v, q)` with `v > 1` and
`0 < q < 1`, in any order, and let `W`, `acc`, `P` be reals with `GapInv W acc P`, `P ≥ 0`,
`W ≥ 0` and `ConstraintsFrom W l`. Then `acc + P · excess l ≤ ∫_{(1, ∞)} (1 - e^{-Q})`, which is
`cStar - 2`. From the initial state `W = acc = 0`, `P = 1` this bounds `excess l`, the excess
formula of `l` in list order, not a revenue.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
SODA 2019 and SIAM J. Comput. 49 (2020); arXiv:1804.00480v2,
Section 3.2, the display after Lemma 4 (Lemma 4 for every index, then
`∫_{vₙ}^∞ ≤ ∫_1^∞`). -/
theorem acc_add_mul_excess_le : ∀ (l : List (ℝ × ℝ)) (W acc P : ℝ), GapInv W acc P → 0 ≤ P →
    0 ≤ W → (∀ a ∈ l, 1 < a.1 ∧ 0 < a.2 ∧ a.2 < 1) → ConstraintsFrom W l →
    acc + P * excess l ≤ ∫ t in Ioi 1, integrand t := by
  intro l
  induction l with
  | nil =>
    intro W acc P hI _ _ _ _
    simp only [excess, mul_zero, add_zero]
    rcases hI with ⟨_, rfl, _⟩ | ⟨y, hy, _, hacc, _⟩
    · exact integral_Ioi_nonneg_of_gt le_rfl
    · exact hacc.trans (potential_le hy)
  | cons a l ih =>
    intro W acc P hI hP hW hl hC
    obtain ⟨h1, h2, h3⟩ := hl a (by simp)
    obtain ⟨hCa, hCl⟩ := hC
    have hI' := step_bound hI hP hW h1 h2 h3 hCa
    have := ih (W + wgt a) _ _ hI' (mul_nonneg hP (by linarith))
      (by linarith [wgt_pos h1 h2 h3]) (fun b hb => hl b (List.mem_cons_of_mem _ hb)) hCl
    simp only [excess]
    linarith

/-! ### From the anonymous constraint to (C3.2) -/

/-- The total weight `∑ᵢ log(1 + vᵢqᵢ/(1 - qᵢ))` of a list of triangular buyers: the left side
of constraint (C3.2) of Jin, Lu, Tang and Xiao when the list is the set of buyers with value at
least the price. -/
noncomputable def sumW (l : List (ℝ × ℝ)) : ℝ := (l.map wgt).sum

lemma constraintsFrom_of : ∀ (l : List (ℝ × ℝ)) (W : ℝ),
    (∀ mid a post, l = mid ++ a :: post → W + sumW mid + wgt a ≤ Rgap a.1) →
    ConstraintsFrom W l := by
  intro l
  induction l with
  | nil => intro _ _; trivial
  | cons a l ih =>
    intro W h
    refine ⟨by simpa [sumW] using h [] a l rfl, ih _ fun mid b post hl => ?_⟩
    have := h (a :: mid) b post (by rw [hl]; rfl)
    simp only [sumW, List.map_cons, List.sum_cons] at this ⊢
    linarith

lemma triRefuse_pos {v q x : ℝ} (hx : 0 < x) (hxv : x ≤ v) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < triRefuse v q x := by
  rw [triRefuse_of_le hx hxv]
  apply div_pos (by nlinarith) (by nlinarith)

/-- Bernoulli's inequality in log form: `log(1 + c) ≤ x log(1 + c / x)` for `x ≥ 1`, `c ≥ 0`. -/
lemma log_one_add_le {c x : ℝ} (hc : 0 ≤ c) (hx : 1 ≤ x) :
    log (1 + c) ≤ x * log (1 + c / x) := by
  have hx0 : 0 < x := by linarith
  have h := one_add_mul_self_le_rpow_one_add (s := c / x)
    (by have := div_nonneg hc hx0.le; linarith) hx
  rw [mul_div_cancel₀ _ hx0.ne'] at h
  have h1 : 0 < 1 + c := by linarith
  rw [← Real.log_rpow (by positivity)]
  exact Real.log_le_log h1 h

lemma sumW_le_neg_log_triProd {x : ℝ} (hx : 1 ≤ x) : ∀ {m : List (ℝ × ℝ)},
    (∀ b ∈ m, x ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1) →
    0 < triProd m x ∧ sumW m ≤ -x * log (triProd m x) := by
  have hx0 : 0 < x := by linarith
  intro m
  induction m with
  | nil => intro _; simp [triProd, sumW]
  | cons b m ih =>
    intro hm
    obtain ⟨hb1, hb2, hb3⟩ := hm b (by simp)
    obtain ⟨hp, hs⟩ := ih fun c hc => hm c (List.mem_cons_of_mem _ hc)
    have ht := triRefuse_pos hx0 hb1 hb2 hb3
    rw [triProd_cons]
    refine ⟨mul_pos ht hp, ?_⟩
    rw [Real.log_mul ht.ne' hp.ne']
    simp only [sumW, List.map_cons, List.sum_cons] at hs ⊢
    have hb : wgt b ≤ -x * log (triRefuse b.1 b.2 x) := by
      unfold wgt
      have hc : 0 ≤ b.1 * b.2 / (1 - b.2) := div_nonneg (by nlinarith) (by linarith)
      have := log_one_add_le hc hx
      have e : triRefuse b.1 b.2 x = (1 + b.1 * b.2 / (1 - b.2) / x)⁻¹ := by
        rw [triRefuse_of_le hx0 hb1]
        have : 1 - b.2 ≠ 0 := by linarith
        field_simp
      rw [e, Real.log_inv]
      linarith
    linarith

lemma triProd_le_mem {L : List (ℝ × ℝ)} (hL : Valid L) {a : ℝ × ℝ} (ha : a ∈ L) (x : ℝ) :
    triProd L x ≤ triRefuse a.1 a.2 x := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rw [triProd_append, triProd_cons]
  have hvs : Valid s := hL.of_subset (fun b hb => List.mem_append_left _ hb)
  have hvt : Valid t :=
    hL.of_subset (fun b hb => List.mem_append_right _ (List.mem_cons_of_mem _ hb))
  have hs := triProd_le_one hvs x
  have hs0 := triProd_nonneg hvs x
  have ht := triProd_le_one hvt x
  have ht0 := triProd_nonneg hvt x
  obtain ⟨h1, h2, h3⟩ := hL a ha
  have hr := triRefuse_nonneg (p := x) h1 h2 h3
  calc triProd s x * (triRefuse a.1 a.2 x * triProd t x) ≤ 1 * (triRefuse a.1 a.2 x * 1) :=
        mul_le_mul hs (mul_le_mul_of_nonneg_left ht hr) (by positivity) zero_le_one
    _ = triRefuse a.1 a.2 x := by ring

/-- **Constraint (C3.2) from the anonymous constraint.** Let `L` be a `Valid` list in
nonincreasing order of value (`L.Pairwise GeFst`; the source's values decrease strictly) whose
buyers have `v > 1` and `0 < q < 1`. If `1 - x⁻² ≤ triProd L x` for every `x > 1`, then
`ConstraintsFrom 0 L`. The hypothesis follows when `L` together with the limiting triangular law
`TRI(∞)` has anonymous revenue formula at most `1` at every `x > 1`
(`one_sub_inv_sq_le_of_equalRevenue`).

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
SODA 2019 and SIAM J. Comput. 49 (2020); arXiv:1804.00480v2,
Section 3.2: (C3.1) relaxed by `ln(1 + x/p) ≥ ln(1 + x)/p` and restricted to the
prices `p = vₖ`. -/
theorem constraintsFrom_zero {L : List (ℝ × ℝ)} (hL : Valid L) (hs : L.Pairwise GeFst)
    (hv : ∀ a ∈ L, 1 < a.1 ∧ 0 < a.2 ∧ a.2 < 1)
    (hc : ∀ x, 1 < x → 1 - (x ^ 2)⁻¹ ≤ triProd L x) : ConstraintsFrom 0 L := by
  apply constraintsFrom_of
  intro mid a post hsplit
  subst hsplit
  obtain ⟨ha1, ha2, ha3⟩ := hv a (by simp)
  set x := a.1
  have hx : 1 < x := ha1
  have hs' := hs
  rw [List.pairwise_append] at hs'
  have hmid : ∀ b ∈ mid ++ [a], x ≤ b.1 ∧ 0 ≤ b.2 ∧ b.2 < 1 := by
    intro b hb
    obtain ⟨-, h2, h3⟩ := hv b (by simp at hb ⊢; tauto)
    refine ⟨?_, h2.le, h3⟩
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact hs'.2.2 b hb a (by simp)
    · exact le_rfl
  obtain ⟨hp, hw⟩ := sumW_le_neg_log_triProd hx.le hmid
  have hle : triProd (mid ++ a :: post) x ≤ triProd (mid ++ [a]) x := by
    rw [triProd_append, triProd_append, triProd_cons, triProd_cons]
    have hvt : Valid post :=
      hL.of_subset (fun b hb => List.mem_append_right _ (List.mem_cons_of_mem _ hb))
    have hpost := triProd_le_one hvt x
    have h0 : 0 ≤ triProd mid x * triRefuse a.1 a.2 x := by
      rw [triProd_append, triProd_cons] at hp
      simp only [triProd, List.map_nil, List.prod_nil, mul_one] at hp
      exact hp.le
    simp only [triProd, List.map_nil, List.prod_nil, mul_one] at hpost h0 ⊢
    nlinarith
  have hc' := hc x hx
  have hpos : 0 < 1 - (x ^ 2)⁻¹ := one_sub_inv_sq_pos hx
  have hlog : log (1 - (x ^ 2)⁻¹) ≤ log (triProd (mid ++ [a]) x) :=
    Real.log_le_log hpos (hc'.trans hle)
  have hsum : sumW (mid ++ [a]) = 0 + sumW mid + wgt a := by
    simp [sumW]
  unfold Rgap
  rw [← hsum]
  nlinarith

end MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap
