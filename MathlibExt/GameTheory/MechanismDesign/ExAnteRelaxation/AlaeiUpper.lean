/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # The upper bound of Alaei et al. on sorted triangular instances

This file proves the upper half of Theorem 1.1 of Alaei, Hartline, Niazadeh, Pountourakis and
Yuan (arXiv:1507.02615v1, §3; the numbering here is that version's) for triangular instances
given in decreasing order of value, in the relaxed form that the reduction of `AlaeiProgram`
produces. Write `V = R` (`AnonymousPricingConstant.R`) and `p* = Q⁻¹(1) = alaeiThreshold`.

* `relaxed_sum_le` (Lemmas 3.3, 3.6 and 3.7, programs (P4)–(P6)): if agents `k < m` with values
  `v k > 1`, revenues `r k ≥ 0` and capacities `q k` with `r k ≤ v k q k` satisfy the prefix
  constraints `∑_{i = 0}^{k} log (1 + r i) ≤ V (v k)` and `∑_{k < m} q k ≤ 1`, then
  `∑_{k < m} r k ≤ V(p*) - 1 + ∑_{k < m} q k ≤ V(p*)`. The values need not be sorted. The proof
  takes the partial sums `S` of `log (1 + r i)` as levels and applies Lemma 3.6 to each agent,
  then telescopes `levelQ`. At a positive level `S` it uses the price `P(S) = levelPrice S`, the
  only price `p > 1` with `V p = S`: the inverse equation `V (P S) = S` is used only at positive
  levels. At level `0` there is no such price (`levelPrice 0 = 2` is a fallback, and
  `V 2 = 2 log (4/3) > 0`); the proof uses `levelQ 0 = 0`, the source's `Q(∞) = 0`, instead.
* `log_add_log_le_sum` (Lemma A.1) and `log_div_le_log_add_div` (Bernoulli's inequality, the
  third relaxation before program (P4)).
* `sorted_sum_le_alaeiRho` (Lemma 3.2 with the above): let `w r q` describe `n` agents with
  values `w` nonincreasing, revenues `0 ≤ r i ≤ 1`, capacities `q i ≥ 0` with `r i ≤ w i q i`, and
  total capacity `∑ q i ≤ 1`, and let every agent of value `w k > 1` satisfy the logarithmic
  price constraint at the price `w k`. Then `∑ r ≤ ρ = 1 + V(p*)`. The capacity hypotheses are
  needed: `n > ρ` agents with `w i = r i = q i = 1` satisfy every other hypothesis (the price
  constraints are vacuous at value `1`) and have total revenue `n`. If the total revenue is at
  most `1`, then `∑ r ≤ 1 ≤ ρ`. Otherwise let `j` be the first index at which the prefix exceeds
  `1`. Set aside the revenues before `j` and just enough of `r j` to reach `1`; the positive
  remainder of `r j` stays in the sum. Low-value terms are bounded by their capacities.

These are statements about the real numbers of the relaxed programs: `r k` plays the role of the
source's `v̄ₖ q̄ₖ`, and nothing here is an auction or a distribution.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open Real Finset
open AnonymousPricingConstant (R strictAntiOn_R)

/-! ### Level prices -/

/-- **The price at a level.** For a real `S > 0`, `levelPrice S` is a price `p > 1` with
`R p = S`, given by the canonical inverse `AnonymousPricingConstant.Rinv`; since `R` decreases
strictly on `(1, ∞)`, it is the only such price. For `S ≤ 0` no price `p > 1` has `R p = S`, and
`levelPrice S = 2` is a fallback, not a solution: `R 2 = 2 log (4/3) > 0`. -/
noncomputable def levelPrice (S : ℝ) : ℝ :=
  if 0 < S then AnonymousPricingConstant.Rinv S else 2

/-- For `S > 0`, `1 < levelPrice S` and `R (levelPrice S) = S`. The hypothesis is needed: at
`S = 0` the fallback `levelPrice 0 = 2` has `R 2 > 0`. -/
theorem levelPrice_spec {S : ℝ} (h : 0 < S) : 1 < levelPrice S ∧ R (levelPrice S) = S := by
  simp only [levelPrice, h, ↓reduceIte]
  exact ⟨AnonymousPricingConstant.one_lt_Rinv h, AnonymousPricingConstant.R_Rinv h⟩

/-- **`Q` at a level.** For a real `S`, `levelQ S = alaeiQ (levelPrice S)` if `S > 0` and `0`
otherwise. For `S > 0` it is the source's `Q` at the price of level `S`. At `S = 0` the value `0`
stands for the source's limit `Q(∞) = 0` (`tendsto_alaeiQ`). The real-valued fallback price here
is `levelPrice 0 = 2`, with `alaeiQ 2 > 0`, not `levelQ 0`. For `S < 0` the value `0` is a
convention.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, proof of Lemma 3.7 (`V(∞) = Q(∞) = 0`, with `v̄₁ = ∞`) and
the existence of `p* = Q⁻¹(1)` (`Q(∞) = 0`). -/
noncomputable def levelQ (S : ℝ) : ℝ := if 0 < S then alaeiQ (levelPrice S) else 0

/-- **One agent, in level form.** Let `S ≥ 0` and `r ≥ 0`, and put `S' = S + log (1 + r)`,
`P = levelPrice` and `Q̂ = levelQ`. Then
`r - log (1 + r) ≤ r / P(S') - (Q̂ S' - Q̂ S)`.

For `S > 0` and `r > 0` this is the first inequality of (11) in Lemma 3.6 of the source with
`p = P(S') < p′ = P(S)` and `p q = r` (then `V(p) - V(p′) = log (1 + r)`). For
`r = 0` both sides are `0`. For `S = 0` the previous price is the source's `p′ = ∞`, with
`Q(∞) = V(∞) = 0`: the bound is the limit form `step_top`, which the source uses only through the
convention `v̄₁ = ∞` in the proof of Lemma 3.7.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, Lemma 3.6 and the proof of Lemma 3.7. -/
theorem step_level {S r : ℝ} (hS : 0 ≤ S) (hr : 0 ≤ r) :
    r - log (1 + r) ≤
      r / levelPrice (S + log (1 + r)) - (levelQ (S + log (1 + r)) - levelQ S) := by
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · subst hr0; simp
  have hL : 0 < log (1 + r) := log_pos (by linarith)
  have hS' : 0 < S + log (1 + r) := by linarith
  obtain ⟨hp, hVp⟩ := levelPrice_spec hS'
  have hQS' : levelQ (S + log (1 + r)) = alaeiQ (levelPrice (S + log (1 + r))) := by
    simp only [levelQ, hS', ↓reduceIte]
  rw [hQS']
  rcases eq_or_lt_of_le hS with hS0 | hSpos
  · subst hS0
    have hq0 : levelQ 0 = 0 := by simp [levelQ]
    rw [hq0, sub_zero]
    exact step_top hp hr (by rw [hVp]; ring)
  · obtain ⟨hp', hVp'⟩ := levelPrice_spec hSpos
    have hQS : levelQ S = alaeiQ (levelPrice S) := by simp only [levelQ, hSpos, ↓reduceIte]
    rw [hQS]
    have hle : levelPrice (S + log (1 + r)) ≤ levelPrice S := by
      by_contra h
      push Not at h
      have := strictAntiOn_R hp' hp h
      rw [hVp, hVp'] at this; linarith
    exact step_finite hp hle hr (by rw [hVp, hVp']; ring)

/-! ### The relaxed program -/

/-- **The relaxed program (P4)–(P6).** Let `m` be a natural number and `r v q : ℕ → ℝ`. Suppose
that for every `k < m`: `r k ≥ 0`, `v k > 1`, `r k ≤ v k * q k`, and the prefix constraint
`∑_{i = 0}^{k} log (1 + r i) ≤ R (v k)` holds; and suppose `∑_{k < m} q k ≤ 1`. Then
`∑_{k < m} r k ≤ R alaeiThreshold - 1 + ∑_{k < m} q k`, so in particular
`∑_{k < m} r k ≤ V(p*)` with `p* = Q⁻¹(1) = alaeiThreshold`.

Nothing is assumed about the indices `k ≥ m`, and the values `v k` need not be sorted. The
source's program (P4) has the variables `v̄ₖ q̄ₖ` in place of `r k`, indices `2, …, n` in place of
`0, …, m - 1`, the constraints (P4.1), the values in decreasing order, and the objective
`1 + ∑ v̄ₖ q̄ₖ`; its Lemma 3.3 makes (P4.1) tight, and Lemmas 3.6 and 3.7 bound (P5) by the value
`1 + V(p*)` of (P6). Here the sum excludes the leading unit. The total-capacity bound is `∑ q ≤ 1`.
The proof uses `r k ≤ v k q k` but not the source's formula (8) for each canonical `q̄ₖ`; it assumes
neither sorting nor tight constraints. Instead each agent is compared with its level price
directly. For `m = 0` the bound reads `0 ≤ V(p*) - 1`, which holds because `V(p*) ≥ 1`.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, §3, programs (P4)–(P6), Lemmas 3.3, 3.6 and 3.7. -/
theorem relaxed_sum_le {m : ℕ} {r v q : ℕ → ℝ} (hr : ∀ k < m, 0 ≤ r k) (hv : ∀ k < m, 1 < v k)
    (hrq : ∀ k < m, r k ≤ v k * q k) (hcap : ∑ k ∈ range m, q k ≤ 1)
    (hcon : ∀ k < m, ∑ i ∈ range (k + 1), log (1 + r i) ≤ R (v k)) :
    ∑ k ∈ range m, r k ≤ R alaeiThreshold - 1 + ∑ k ∈ range m, q k := by
  set S : ℕ → ℝ := fun k => ∑ i ∈ range k, log (1 + r i) with hSdef
  have hlog0 : ∀ k < m, 0 ≤ log (1 + r k) := fun k hk => log_nonneg (by linarith [hr k hk])
  have hS0 : ∀ k ≤ m, 0 ≤ S k := fun k hk => sum_nonneg fun i hi =>
    hlog0 i (lt_of_lt_of_le (mem_range.1 hi) hk)
  have hSsucc : ∀ k, S (k + 1) = S k + log (1 + r k) := fun k => sum_range_succ _ _
  have hq0 : ∀ k < m, 0 ≤ q k := by
    intro k hk
    by_contra h
    push Not at h
    have := hrq k hk
    nlinarith [hr k hk, hv k hk]
  -- each agent
  have key : ∀ k < m, r k - log (1 + r k) ≤ q k - (levelQ (S (k + 1)) - levelQ (S k)) := by
    intro k hk
    have hstep := step_level (hS0 k hk.le) (hr k hk)
    rw [← hSsucc] at hstep
    have hprice : r k / levelPrice (S (k + 1)) ≤ q k := by
      rcases eq_or_lt_of_le (hr k hk) with h0 | hpos
      · rw [← h0, zero_div]; exact hq0 k hk
      have hSk1 : 0 < S (k + 1) := by
        rw [hSsucc]; linarith [hS0 k hk.le, log_pos (show 1 < 1 + r k by linarith)]
      obtain ⟨hp, hVp⟩ := levelPrice_spec hSk1
      have hge : v k ≤ levelPrice (S (k + 1)) := by
        by_contra h
        push Not at h
        have := strictAntiOn_R hp (hv k hk) h
        rw [hVp] at this
        have := hcon k hk
        linarith
      calc r k / levelPrice (S (k + 1)) ≤ r k / v k :=
            div_le_div_of_nonneg_left (hr k hk) (by linarith [hv k hk]) hge
        _ ≤ q k := by
            rw [div_le_iff₀ (by linarith [hv k hk])]; linarith [hrq k hk]
    linarith
  have hsum := sum_le_sum fun k hk => key k (mem_range.1 hk)
  rw [sum_sub_distrib, sum_sub_distrib, sum_range_sub (fun k => levelQ (S k))] at hsum
  have hS0' : S 0 = 0 := by simp [hSdef]
  have hlq0 : levelQ (S 0) = 0 := by rw [hS0']; simp [levelQ]
  rw [hlq0, sub_zero] at hsum
  have hSm : ∑ k ∈ range m, log (1 + r k) = S m := rfl
  rw [hSm] at hsum
  -- `∑ r ≥ S m`
  have hrS : S m ≤ ∑ k ∈ range m, r k := sum_le_sum fun k hk => by
    have := log_le_sub_one_of_pos (show 0 < 1 + r k by linarith [hr k (mem_range.1 hk)])
    linarith
  have hV1 := one_le_alaeiV_alaeiThreshold
  rcases eq_or_lt_of_le (hS0 m le_rfl) with hSm0 | hSmpos
  · rw [← hSm0] at hsum
    have : levelQ 0 = 0 := by simp [levelQ]
    rw [this] at hsum
    linarith
  · obtain ⟨hP, hVP⟩ := levelPrice_spec hSmpos
    have hlq : levelQ (S m) = alaeiQ (levelPrice (S m)) := by simp only [levelQ, hSmpos, ↓reduceIte]
    rw [hlq] at hsum
    have hQle : alaeiQ (levelPrice (S m)) ≤ 1 := by linarith
    have hge := (alaeiQ_le_one_iff hP).1 hQle
    have hanti := alaeiV_sub_alaeiQ_antitoneOn one_lt_alaeiThreshold hP hge
    simp only at hanti
    rw [alaeiQ_alaeiThreshold, hVP] at hanti
    linarith

/-! ### Lemma A.1 and Bernoulli's inequality -/

theorem one_add_sum_le_prod {z : ℕ → ℝ} {k : ℕ} (hz : ∀ i < k, 0 ≤ z i) :
    1 + ∑ i ∈ range k, z i ≤ ∏ i ∈ range k, (1 + z i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, prod_range_succ]
    have ih' := ih fun i hi => hz i (by omega)
    have hzk := hz k (by omega)
    have hS : 0 ≤ ∑ i ∈ range k, z i := sum_nonneg fun i hi => hz i (by
      have := mem_range.1 hi; omega)
    nlinarith [mul_nonneg hS hzk, mul_le_mul_of_nonneg_right ih' hzk]

/-- **Lemma A.1.** Let `j` be a natural number, `z i ≥ 0` for `i ≤ j`, and `a ≥ 0`. If
`a + b = ∑_{i = 0}^{j} z i` and `a ≤ z j ≤ b`, then
`log (1 + a) + log (1 + b) ≤ ∑_{i = 0}^{j} log (1 + z i)`. (`b ≥ 0` follows from `b ≥ z j ≥ 0`.)
For `j = 0` the hypotheses force `a = 0` and `b = z 0`, and the two sides are equal.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, Lemma A.1, with `m = j + 1` and `z₁, …, z_m` the values
`z 0, …, z j`. -/
theorem log_add_log_le_sum {z : ℕ → ℝ} {j : ℕ} {a b : ℝ} (hz : ∀ i < j + 1, 0 ≤ z i)
    (ha : 0 ≤ a) (hab : a + b = ∑ i ∈ range (j + 1), z i) (haz : a ≤ z j) (hzb : z j ≤ b) :
    log (1 + a) + log (1 + b) ≤ ∑ i ∈ range (j + 1), log (1 + z i) := by
  have hpos : ∀ i ∈ range (j + 1), 1 + z i ≠ 0 := fun i hi => by
    linarith [hz i (mem_range.1 hi)]
  rw [← log_prod hpos, ← log_mul (by linarith) (by linarith [ha.trans haz, hzb])]
  refine log_le_log (by nlinarith [ha.trans haz]) ?_
  set S := ∑ i ∈ range j, z i
  have hS : 1 + S ≤ ∏ i ∈ range j, (1 + z i) := one_add_sum_le_prod fun i hi => hz i (by omega)
  rw [prod_range_succ]
  rw [sum_range_succ] at hab
  have hzj : 0 ≤ z j := hz j (by omega)
  have hbal : (1 + a) * (1 + b) ≤ (1 + S) * (1 + z j) := by nlinarith
  calc (1 + a) * (1 + b) ≤ (1 + S) * (1 + z j) := hbal
    _ ≤ (∏ i ∈ range j, (1 + z i)) * (1 + z j) :=
        mul_le_mul_of_nonneg_right hS (by linarith)

/-- **Bernoulli's inequality, in logarithms.** For real `p ≥ 1` and `r ≥ 0`,
`log (1 + r) / p ≤ log (1 + r / p)`.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, §3: the fact `(1/a) ln (1 + b) ≤ ln (1 + b/a)` for `a ≥ 1`,
`b ≥ 0` behind the third relaxation before program (P4), which replaces each term
`ln (1 + v̄ᵢ q̄ᵢ / v̄ₖ)` of the constraint by the smaller `(1/v̄ₖ) ln (1 + v̄ᵢ q̄ᵢ)`. Equality
holds at `p = 1` and at `r = 0`. -/
theorem log_div_le_log_add_div {p r : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r) :
    log (1 + r) / p ≤ log (1 + r / p) := by
  have hp0 : 0 < p := by linarith
  have hb := one_add_mul_self_le_rpow_one_add (s := r / p)
    (by have : 0 ≤ r / p := div_nonneg hr hp0.le; linarith) hp
  rw [mul_div_cancel₀ _ hp0.ne'] at hb
  have hlog := log_le_log (by linarith) hb
  rw [log_rpow (by positivity)] at hlog
  rw [div_le_iff₀ hp0]; linarith

/-- **A logarithmic identity.** For real `p > 1`,
`log (p / (p - 1)) - log (1 + 1 / p) = log (p ^ 2 / (p ^ 2 - 1))`, that is, `R p / p`. -/
theorem log_div_sub_log_one_add {p : ℝ} (hp : 1 < p) :
    log (p / (p - 1)) - log (1 + 1 / p) = log (p ^ 2 / (p ^ 2 - 1)) := by
  have hp0 : 0 < p := by linarith
  rw [← log_div (div_pos hp0 (by linarith)).ne' (by positivity)]
  congr 1
  have : p - 1 ≠ 0 := by linarith
  have : p ^ 2 - 1 ≠ 0 := (sq_sub_one_pos hp).ne'
  field_simp
  ring

/-! ### Sorted instances -/

/-- **Upper bound for a sorted instance (Lemma 3.2 with Lemmas 3.3–3.7).** Let `n` be a natural
number and `w r q : ℕ → ℝ` with, for all indices below `n`: values `w` nonincreasing
(`w k ≤ w i` for `i ≤ k < n`), revenues `0 ≤ r i ≤ 1`, capacities `q i ≥ 0` and
`r i ≤ w i * q i`; let `∑_{i < n} q i ≤ 1`; and let every index `k < n` with `w k > 1` satisfy the
logarithmic price constraint `∑_{i = 0}^{k} log (1 + r i / w k) ≤ log (w k / (w k - 1))`. Then
`∑_{i < n} r i ≤ alaeiRho = 1 + V(p*)`.

The prices are the values `w k > 1`; the agents of value at most `1` enter only through
`r i ≤ w i * q i ≤ q i`. If total revenue is at most `1`, the claim follows from `1 ≤ alaeiRho`.
Otherwise let `j` be the first index where the inclusive prefix exceeds `1`. The proof sets aside
`1` using all earlier revenues and `δ = 1 - ∑_{i < j} r i` from index `j`; `r j - δ > 0` remains.
It applies `relaxed_sum_le` to the residual high-value prefix and bounds the rest by capacity. The
capacity hypotheses are needed: for an integer `n > alaeiRho`, `w i = r i = q i = 1` satisfies
all other hypotheses and has `∑ r i = n`.

The values are not assumed nonnegative: a negative `w i` is allowed, and then
`0 ≤ r i ≤ w i q i` with `q i ≥ 0` forces both `r i = 0` and `q i = 0`. In
the source the values are the decreasingly sorted `v̄ᵢ ≥ 0` of a feasible point of (P3), with
`r i = v̄ᵢ q̄ᵢ ≤ 1`, and the hypothesis is the second relaxation of the price constraint (P3.1),
with the factors `1 - q̄ᵢ` dropped.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, §3, Lemma 3.2 and its proof in the appendix. -/
theorem sorted_sum_le_alaeiRho {n : ℕ} {w r q : ℕ → ℝ}
    (hanti : ∀ i k, i ≤ k → k < n → w k ≤ w i) (hr : ∀ i < n, 0 ≤ r i)
    (hr1 : ∀ i < n, r i ≤ 1) (hrq : ∀ i < n, r i ≤ w i * q i) (hq : ∀ i < n, 0 ≤ q i)
    (hcap : ∑ i ∈ range n, q i ≤ 1)
    (hcon : ∀ k < n, 1 < w k →
      ∑ i ∈ range (k + 1), log (1 + r i / w k) ≤ log (w k / (w k - 1))) :
    ∑ i ∈ range n, r i ≤ alaeiRho := by
  have hρ := two_le_alaeiRho
  by_cases htot : ∑ i ∈ range n, r i ≤ 1
  · linarith
  push Not at htot
  have hex : ∃ j, j < n ∧ 1 < ∑ i ∈ range (j + 1), r i := ⟨n - 1, by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at htot; linarith
    · exact ⟨by omega, by rwa [Nat.sub_add_cancel h]⟩⟩
  classical
  set j := Nat.find hex with hjdef
  obtain ⟨hjn, hj1⟩ := Nat.find_spec hex
  have hjprev : ∑ i ∈ range j, r i ≤ 1 := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h]; simp
    · have := Nat.find_min hex (show j - 1 < j by omega)
      push Not at this
      have h' := this (by omega)
      rwa [Nat.sub_add_cancel h] at h'
  set δ := 1 - ∑ i ∈ range j, r i with hδ
  have hδ0 : 0 ≤ δ := by linarith
  have hδr : δ < r j := by rw [sum_range_succ] at hj1; linarith
  -- the merged instance, indexed from `j`
  set N := n - j with hN
  set rt : ℕ → ℝ := fun t => if t = 0 then r j - δ else r (j + t) with hrt
  set vt : ℕ → ℝ := fun t => w (j + t)
  set qt : ℕ → ℝ := fun t => q (j + t)
  have hrt0 : ∀ t < N, 0 ≤ rt t := fun t ht => by
    simp only [hrt]; split_ifs
    · linarith
    · exact hr _ (by omega)
  have hrtq : ∀ t < N, rt t ≤ vt t * qt t := fun t ht => by
    simp only [hrt, vt, qt]; split_ifs with h
    · subst h; simp only [add_zero]; linarith [hrq j hjn]
    · exact hrq _ (by omega)
  have hqt0 : ∀ t < N, 0 ≤ qt t := fun t ht => hq _ (by omega)
  -- the agents of value above `1` form a prefix `t < m`
  have hexm : ∃ t, N ≤ t ∨ vt t ≤ 1 := ⟨N, Or.inl le_rfl⟩
  set m := Nat.find hexm with hmdef
  have hm_high : ∀ t < m, t < N ∧ 1 < vt t := fun t ht => by
    have := Nat.find_min hexm ht
    push Not at this
    exact this
  have hmN : m ≤ N := Nat.find_min' hexm (Or.inl le_rfl)
  have hm_low : ∀ t, m ≤ t → t < N → vt t ≤ 1 := by
    intro t hmt htN
    have hspec := Nat.find_spec hexm
    have hm1 : vt m ≤ 1 := by
      rcases hspec with h | h
      · omega
      · exact h
    exact (hanti (j + m) (j + t) (by omega) (by omega)).trans hm1
  -- the price constraints of the merged agents
  have hcont : ∀ t < m, ∑ s ∈ range (t + 1), log (1 + rt s) ≤ R (vt t) := by
    intro t ht
    obtain ⟨htN, hv1⟩ := hm_high t ht
    set p := vt t with hp
    have hp0 : 0 < p := by linarith
    have hc := hcon (j + t) (by omega) hv1
    -- split the constraint at `j`
    rw [show j + t + 1 = (j + 1) + t by ring, sum_range_add] at hc
    have hA1 := log_add_log_le_sum (z := fun i => r i / p) (j := j)
      (a := (r j - δ) / p) (b := 1 / p)
      (fun i hi => div_nonneg (hr i (by omega)) hp0.le) (div_nonneg (by linarith) hp0.le)
      (by rw [← sum_div, ← add_div, sum_range_succ, hδ]; ring)
      (div_le_div_of_nonneg_right (by linarith) hp0.le)
      (div_le_div_of_nonneg_right (hr1 j hjn) hp0.le)
    -- the merged agents in Bernoulli form
    have hB : ∑ s ∈ range (t + 1), log (1 + rt s) / p ≤
        log (1 + (r j - δ) / p) + ∑ s ∈ range t, log (1 + r (j + 1 + s) / p) := by
      rw [sum_range_succ']
      have h0 : rt 0 = r j - δ := by simp [hrt]
      rw [h0, add_comm]
      refine add_le_add (log_div_le_log_add_div hv1.le (by linarith)) (sum_le_sum fun s hs => ?_)
      have : rt (s + 1) = r (j + 1 + s) := by
        simp only [hrt, show s + 1 ≠ 0 by omega, ↓reduceIte]; congr 1; ring
      rw [this]
      exact log_div_le_log_add_div hv1.le (hr _ (by have := mem_range.1 hs; omega))
    have hsum : ∑ s ∈ range (t + 1), log (1 + rt s) / p ≤ log (p ^ 2 / (p ^ 2 - 1)) := by
      rw [← log_div_sub_log_one_add hv1]
      have e : (fun i => log (1 + r i / p)) = fun i => log (1 + r i / w (j + t)) := rfl
      linarith
    rw [← sum_div, div_le_iff₀ hp0] at hsum
    rw [R]; linarith
  -- apply the relaxed program to the prefix
  have hcapt : ∑ t ∈ range m, qt t ≤ 1 := by
    refine le_trans ?_ hcap
    calc ∑ t ∈ range m, qt t ≤ ∑ t ∈ range N, qt t :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hmN) fun t ht _ =>
            hqt0 t (mem_range.1 ht)
      _ ≤ ∑ i ∈ range n, q i := by
          have hsplit : ∑ i ∈ range n, q i = ∑ i ∈ range j, q i + ∑ t ∈ range N, qt t := by
            rw [show n = j + N by omega, sum_range_add]
          rw [hsplit]
          linarith [sum_nonneg fun i (hi : i ∈ range j) => hq i (by have := mem_range.1 hi; omega)]
  have hhigh := relaxed_sum_le (m := m) (r := rt) (v := vt) (q := qt)
    (fun t ht => hrt0 t (lt_of_lt_of_le ht hmN)) (fun t ht => (hm_high t ht).2)
    (fun t ht => hrtq t (lt_of_lt_of_le ht hmN)) hcapt hcont
  -- the remaining agents are bounded by their capacity
  have hlow : ∑ t ∈ Ico m N, rt t ≤ ∑ t ∈ Ico m N, qt t := sum_le_sum fun t ht => by
    obtain ⟨hmt, htN⟩ := mem_Ico.1 ht
    have h1 := hrtq t htN
    have h2 := hm_low t hmt htN
    nlinarith [hqt0 t htN]
  have hcapN : ∑ t ∈ range N, qt t ≤ 1 := by
    refine le_trans ?_ hcap
    rw [show n = j + N by omega, sum_range_add]
    linarith [sum_nonneg fun i (hi : i ∈ range j) => hq i (by have := mem_range.1 hi; omega)]
  have hsplitN : ∀ f : ℕ → ℝ, ∑ t ∈ range N, f t = ∑ t ∈ range m, f t + ∑ t ∈ Ico m N, f t :=
    fun f => (sum_range_add_sum_Ico f hmN).symm
  have htotal : ∑ t ∈ range N, rt t ≤ R alaeiThreshold := by
    rw [hsplitN rt]
    have := hsplitN qt
    linarith
  -- reassemble
  have hN1 : 0 < N := by omega
  have hrsum : ∑ i ∈ range n, r i = 1 + ∑ t ∈ range N, rt t := by
    rw [show n = j + N by omega, sum_range_add]
    obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [hN', sum_range_succ', sum_range_succ']
    have h0 : rt 0 = r j - δ := by simp [hrt]
    have hs : ∀ s ∈ range N', rt (s + 1) = r (j + (s + 1)) := fun s _ => by
      simp only [hrt, show s + 1 ≠ 0 by omega, ↓reduceIte]
    rw [sum_congr rfl hs, h0]
    simp only [add_zero]
    linarith
  unfold alaeiRho
  linarith

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
