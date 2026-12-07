/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.RevenueCurve
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Ex ante relaxation versus anonymous pricing: the triangular program

Alaei, Hartline, Niazadeh, Pountourakis and Yuan (*Games Econ. Behav.* 118 (2019) 494–510;
author version arXiv:1507.02615v1) bound the ratio `ρ` of the ex ante relaxation to the optimal
anonymous price over regular instances. Their reduction (Lemma 3.1 of the author version)
replaces each regular bidder by a *triangular* bidder `Tri(v̄, q̄)` with `v̄ ≥ 0` and
`0 ≤ q̄ ≤ 1`, whose revenue curve is the triangle with vertices `(0, 0)`, `(q̄, v̄ q̄)`, `(1, 0)`
when `q̄ < 1`: this keeps the ex ante revenue and can only lower every anonymous-pricing
revenue. At a positive price `p`, a triangular bidder accepts with probability
`v̄ q̄ / (p (1 - q̄) + v̄ q̄)` if `p ≤ v̄` and with probability `0` if `p > v̄`; at `p = v̄ > 0`
this is the atom `q̄` at `v̄`, which buys at equality. For independent bidders accepting a positive
price `p` with probabilities `s i`, anonymous pricing at `p` earns `p (1 - ∏ i, (1 - s i))`. The
ratio is then the value of program (P3) of the author version (§3):

`ρ = sup { ∑ v̄ᵢ q̄ᵢ | v̄ᵢ, q̄ᵢ ≥ 0, ∑ q̄ᵢ ≤ 1, PRICEREV(p) ≤ 1 for all p ≥ 1 }`,

where the restriction `p ≥ 1` loses nothing, since a price `p < 1` earns at most `p`. The
program uses only positive prices; `triSale`, `priceRev` and `triPriceRev` are total functions,
and at a negative price they are not probabilities or revenues.

Here `ρ` is recorded by its defining property, cross-multiplied to avoid dividing by a zero or
unbounded optimal price: `IsTriangularAPBound c` says `∑ v̄ᵢ q̄ᵢ ≤ c M` for every triangular
instance and every bound `M` on its anonymous-pricing revenues. The paper's closed form
`ρ = 1 + V(Q⁻¹(1))` and its numerical value `≈ e` are not formalized here.

## Main results

* `triPriceRev_le_of_le_at_values`: for a bound `M ≥ 0`, to bound the anonymous pricing revenue
  of a triangular instance by `M` at every positive price, it suffices to check
  `triPriceRev v̄ q̄ (v̄ k) ≤ M` for each bidder `k` (so each `n` gives finitely many binding
  constraints). The sign of `M` is needed: with no bidders every check holds vacuously for
  `M = -1`, while the revenue at price `1` is `0`. This is not an attainment statement: with no
  bidders, or with all values `0`, there is no positive value to check.
* `exAnteRevenue_triangle`: with `v̄ᵢ ≥ 0`, `q̄ᵢ ≥ 0` and `∑ q̄ᵢ ≤ 1`, the ex ante revenue of the
  triangular curves is `∑ v̄ᵢ q̄ᵢ`, eq. (6) of the author version.
* `triSale_le_saleProb`: a regular bidder (continuous positive density on `[a, b]`, `a ≥ 0`)
  accepts every positive price at least as often as the triangular bidder built from a point of
  its revenue curve (the reduction of Lemma 3.1).
* `exAnteRevenue_le_mul_of_isTriangularAPBound`: for every `c` with `IsTriangularAPBound c`,
  the ex ante revenue of a regular instance is at most `c` times any bound on its anonymous
  pricing revenues. Combined with `integral_sum_payment_le_exAnteRevenue_of_regular`, the
  optimal auction is within the same factor.
* Conditional lower bounds: if `IsTriangularAPBound c`, then `4/3 ≤ c`
  (`four_thirds_le_of_isTriangularAPBound`), `2 - ε ≤ c` for `0 < ε < 1`
  (`two_sub_le_of_isTriangularAPBound`), `2 ≤ c` (`two_le_of_isTriangularAPBound`),
  `2.22 < c` (`lowerBound_three_of_isTriangularAPBound`) and `2.38 < c`
  (`lowerBound_four_of_isTriangularAPBound`). The bounds `4/3`, `2.22` and `2.38` each come from
  one explicit rational instance; `2 - ε` comes from a two-bidder family with a real parameter
  `ε`, and `2` is its limit as `ε → 0`.

## Scope

The reduction is proved for the class of `RevenueCurve` (continuous positive densities on
compact intervals with nonnegative values). Triangular bidders themselves have atoms and lie
outside that class; transferring the lower bounds on `c` to the ratio over regular
distributions needs a distribution model with atoms. The finiteness of `ρ` (the existence of
any `c` with `IsTriangularAPBound c`) is the paper's upper bound and is not proved here.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open Set

/-- **Sale probability of a triangular bidder.** The total function
`triSale v q p = if v < p then 0 else v q / (p (1 - q) + v q)`. For `v ≥ 0`, `0 ≤ q ≤ 1` and a
positive price `p` it is the probability that `Tri(v, q)` accepts `p` (`triSale_mem`), from the
CDF in eq. (4) of the author version of Alaei et al. (2019): `v q / (p (1 - q) + v q)` for
`p ≤ v` and `0` for `p > v`; at `p = v > 0` it is the atom `q`, which buys at equality. At a
negative price it need not lie in `[0, 1]` (`triSale 2 (1/2) (-1) = 2`). -/
noncomputable def triSale (v q p : ℝ) : ℝ := if v < p then 0 else v * q / (p * (1 - q) + v * q)

/-- **Anonymous pricing revenue from sale probabilities.** The total function
`priceRev s p = p (1 - ∏ i, (1 - s i))`. For a price `p ≥ 0` and independent bidders accepting
`p` with probabilities `s i ∈ [0, 1]`, it is the price times the probability that some bidder
accepts, the expected revenue of posting `p` (eq. (1) of the author version of Alaei et al.,
2019). -/
def priceRev {κ : Type*} [Fintype κ] (s : κ → ℝ) (p : ℝ) : ℝ := p * (1 - ∏ i, (1 - s i))

/-- Anonymous pricing revenue of a triangular instance at price `p`:
`triPriceRev v q p = p (1 - ∏ i, (1 - triSale (v i) (q i) p))`. For `v i ≥ 0`, `0 ≤ q i ≤ 1` and
a positive price `p` it is the expected revenue of posting `p` to independent bidders
`Tri(v i, q i)` (eq. (5) of the author version of Alaei et al., 2019). -/
noncomputable def triPriceRev {κ : Type*} [Fintype κ] (v q : κ → ℝ) (p : ℝ) : ℝ :=
  priceRev (fun i => triSale (v i) (q i) p) p

/-- **The defining property of `ρ`, cross-multiplied.** `c` bounds the ratio of the ex ante
revenue `∑ v̄ᵢ q̄ᵢ` to the optimal anonymous price over all triangular instances with
`∑ q̄ᵢ ≤ 1` (program (P3) of Alaei et al. 2019): every bound `M` on the anonymous-pricing
revenues gives `∑ v̄ᵢ q̄ᵢ ≤ c M`. -/
def IsTriangularAPBound (c : ℝ) : Prop :=
  ∀ (n : ℕ) (v q : Fin n → ℝ), (∀ i, 0 ≤ v i) → (∀ i, 0 ≤ q i) → ∑ i, q i ≤ 1 →
    ∀ M : ℝ, (∀ p, 0 < p → triPriceRev v q p ≤ M) → ∑ i, v i * q i ≤ c * M

theorem triSale_mem {v q p : ℝ} (hv : 0 ≤ v) (hq : q ∈ Icc (0 : ℝ) 1) (hp : 0 < p) :
    triSale v q p ∈ Icc (0 : ℝ) 1 := by
  unfold triSale
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · have hd : 0 ≤ p * (1 - q) + v * q :=
      add_nonneg (mul_nonneg hp.le (sub_nonneg.2 hq.2)) (mul_nonneg hv hq.1)
    refine ⟨div_nonneg (mul_nonneg hv hq.1) hd, div_le_one_of_le₀ ?_ hd⟩
    linarith [mul_nonneg hp.le (sub_nonneg.2 hq.2)]

/-- **Monotonicity of anonymous pricing in the price.** Let `p ≥ 0` and let `s i, s' i ∈ [0, 1]`
with `s' i ≤ s i` and `p s i ≤ p' s' i` for every `i`. Then over any finite set `S`,
`p (1 - ∏ i ∈ S, (1 - s i)) ≤ p' (1 - ∏ i ∈ S, (1 - s' i))`, and the left side is nonnegative:
each step writes the revenue as `p s j + (1 - s j) · (revenue of the others)`. -/
theorem priceRev_mono_aux {κ : Type*} (S : Finset κ) {s s' : κ → ℝ} {p p' : ℝ} (hp : 0 ≤ p)
    (h01 : ∀ i, s i ∈ Icc (0 : ℝ) 1) (h01' : ∀ i, s' i ∈ Icc (0 : ℝ) 1)
    (hanti : ∀ i, s' i ≤ s i) (hmono : ∀ i, p * s i ≤ p' * s' i) :
    p * (1 - ∏ i ∈ S, (1 - s i)) ≤ p' * (1 - ∏ i ∈ S, (1 - s' i)) ∧
      0 ≤ p * (1 - ∏ i ∈ S, (1 - s i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    obtain ⟨ih1, ih0⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : ∀ (x : ℝ) (t : κ → ℝ), x * (1 - (1 - t j) * ∏ i ∈ S, (1 - t i)) =
        x * t j + (1 - t j) * (x * (1 - ∏ i ∈ S, (1 - t i))) := by intro x t; ring
    rw [e, e]
    have hsj := h01 j
    have hsj' := h01' j
    have k1 : (1 - s j) * (p * (1 - ∏ i ∈ S, (1 - s i))) ≤
        (1 - s' j) * (p * (1 - ∏ i ∈ S, (1 - s i))) :=
      mul_le_mul_of_nonneg_right (by linarith [hanti j]) ih0
    have k2 : (1 - s' j) * (p * (1 - ∏ i ∈ S, (1 - s i))) ≤
        (1 - s' j) * (p' * (1 - ∏ i ∈ S, (1 - s' i))) :=
      mul_le_mul_of_nonneg_left ih1 (by linarith [hsj'.2])
    refine ⟨by linarith [hmono j], ?_⟩
    have := mul_nonneg (sub_nonneg.2 hsj.2) ih0
    have := mul_nonneg hp hsj.1
    linarith

/-- **One triangular bidder between values.** Let `v ≥ 0`, `0 ≤ q ≤ 1` and `0 < p ≤ p'` with
`v < p ↔ v < p'`. Then `triSale v q p' ≤ triSale v q p` and
`p * triSale v q p ≤ p' * triSale v q p'`. -/
theorem triSale_anti_and_mul_mono {v q p p' : ℝ} (hv : 0 ≤ v) (hq : q ∈ Icc (0 : ℝ) 1)
    (hp : 0 < p) (hpp : p ≤ p') (hact : v < p ↔ v < p') :
    triSale v q p' ≤ triSale v q p ∧ p * triSale v q p ≤ p' * triSale v q p' := by
  have hp' : 0 < p' := lt_of_lt_of_le hp hpp
  unfold triSale
  by_cases hi : v < p
  · have hi' := hact.1 hi
    simp [hi, hi']
  have hi' : ¬ v < p' := fun h => hi (hact.2 h)
  simp only [hi, hi', ↓reduceIte]
  have hA : 0 ≤ v * q := mul_nonneg hv hq.1
  have hB : 0 ≤ 1 - q := sub_nonneg.2 hq.2
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · rw [← hA0]; simp
  have hd : 0 < p * (1 - q) + v * q := by positivity
  have hd' : 0 < p' * (1 - q) + v * q := by positivity
  constructor
  · rw [div_le_div_iff₀ hd' hd]
    nlinarith [mul_le_mul_of_nonneg_right hpp hB]
  · rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hd hd']
    nlinarith [mul_le_mul_of_nonneg_right hpp (mul_nonneg hA hA)]

/-- **Monotonicity between values.** Let `v i ≥ 0` and `0 ≤ q i ≤ 1`. If `0 < p ≤ p'` and every
`v i` is on the same side of `p` and `p'` (`v i < p ↔ v i < p'`), then
`triPriceRev v q p ≤ triPriceRev v q p'`. -/
theorem triPriceRev_mono {κ : Type*} [Fintype κ] {v q : κ → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) {p p' : ℝ} (hp : 0 < p) (hpp : p ≤ p')
    (hact : ∀ i, v i < p ↔ v i < p') : triPriceRev v q p ≤ triPriceRev v q p' :=
  (priceRev_mono_aux Finset.univ (s := fun i => triSale (v i) (q i) p)
    (s' := fun i => triSale (v i) (q i) p') (p' := p') hp.le
    (fun i => triSale_mem (hv i) (hq i) hp)
    (fun i => triSale_mem (hv i) (hq i) (lt_of_lt_of_le hp hpp))
    (fun i => (triSale_anti_and_mul_mono (hv i) (hq i) hp hpp (hact i)).1)
    (fun i => (triSale_anti_and_mul_mono (hv i) (hq i) hp hpp (hact i)).2)).1

/-- If every acceptance probability is `0`, then `priceRev s p = 0` at every price `p`. -/
theorem priceRev_eq_zero_of_forall_eq_zero {κ : Type*} [Fintype κ] {s : κ → ℝ} {p : ℝ}
    (h : ∀ i, s i = 0) : priceRev s p = 0 := by
  simp [priceRev, h]

/-- **It suffices to check an upper bound at the values.** Let `v i ≥ 0` and `0 ≤ q i ≤ 1`. If
`M ≥ 0` and `triPriceRev v q (v k) ≤ M` for every index `k`, then `triPriceRev v q p ≤ M` for
every positive price `p`. No price attaining a maximum is asserted: with no bidders, or with all
values `0`, the hypothesis checks no positive price. -/
theorem triPriceRev_le_of_le_at_values {κ : Type*} [Fintype κ] {v q : κ → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) {M : ℝ} (hM : 0 ≤ M)
    (hk : ∀ k, triPriceRev v q (v k) ≤ M) {p : ℝ} (hp : 0 < p) : triPriceRev v q p ≤ M := by
  classical
  set A := Finset.univ.filter fun i => p ≤ v i with hA
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · have hall : ∀ i, triSale (v i) (q i) p = 0 := by
      intro i
      have : i ∉ A := by rw [hAe]; exact Finset.notMem_empty i
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
      simp [triSale, this]
    rw [triPriceRev, priceRev_eq_zero_of_forall_eq_zero hall]; exact hM
  · obtain ⟨k, hkA, hkmin⟩ := A.exists_min_image v hAne
    have hpk : p ≤ v k := (Finset.mem_filter.1 hkA).2
    refine (triPriceRev_mono hv hq hp hpk fun i => ⟨fun h => lt_of_lt_of_le h hpk, ?_⟩).trans
      (hk k)
    intro h
    by_contra hpi
    have hiA : i ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ i, not_lt.1 hpi⟩
    exact absurd (hkmin i hiA) (not_le.2 h)

/-! ### The ex ante revenue of a triangular instance -/

/-- The triangular revenue curve:
`triCurve v q x = if x ≤ q then v x else v q (1 - x) / (1 - q)`. For `0 ≤ q < 1` it is the
triangle with vertices `(0, 0)`, `(q, v q)`, `(1, 0)` on `[0, 1]`; for `q = 1` it is the line
`x ↦ v x` on `[0, 1]`, ending at `(1, v)`. -/
noncomputable def triCurve (v q x : ℝ) : ℝ := if x ≤ q then v * x else v * q * (1 - x) / (1 - q)

theorem triCurve_le {v q x : ℝ} (hv : 0 ≤ v) (hq : q ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    triCurve v q x ≤ v * q := by
  unfold triCurve
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h hv
  · have hq1 : q < 1 := lt_of_lt_of_le (not_le.1 h) hx.2
    have hpos : 0 < 1 - q := sub_pos.2 hq1
    rw [div_le_iff₀ hpos]
    have : 1 - x ≤ 1 - q := by linarith [not_le.1 h]
    exact mul_le_mul_of_nonneg_left this (mul_nonneg hv hq.1)

/-- **Eq. (6) of the author version.** If every `v i ≥ 0` and `q i ≥ 0` and `∑ i, q i ≤ 1`, the ex
ante revenue of the triangular curves `triCurve (v i) (q i)` is `∑ i, v i * q i`. The signs are
needed: for one curve with `v = -1`, `q = 1/2` the sale probability `0` earns `0 > -1/2`. -/
theorem exAnteRevenue_triangle {κ : Type*} [Fintype κ] {v q : κ → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hq0 : ∀ i, 0 ≤ q i) (hq : ∑ i, q i ≤ 1) :
    exAnteRevenue (fun i => triCurve (v i) (q i)) = ∑ i, v i * q i := by
  have hfe : IsExAnteFeasible q := ⟨hq0, hq⟩
  have hqi : ∀ i, q i ∈ Icc (0 : ℝ) 1 := hfe.mem_Icc
  refine le_antisymm (exAnteRevenue_le fun x hx =>
    Finset.sum_le_sum fun i _ => triCurve_le (hv i) (hqi i) (hx.mem_Icc i)) ?_
  have hbdd : BddAbove (exAnteValues fun i => triCurve (v i) (q i)) :=
    ⟨∑ i, v i * q i, by
      rintro _ ⟨x, hx, rfl⟩
      exact Finset.sum_le_sum fun i _ => triCurve_le (hv i) (hqi i) (hx.mem_Icc i)⟩
  have := sum_le_exAnteRevenue hbdd hfe
  simpa [triCurve] using this

/-! ### Reduction of regular bidders to triangular bidders -/

variable {f : ℝ → ℝ} {a b : ℝ}

/-- **Sale probability at any price.** `saleProb f a b p = survival f a (max a (min b p))`, the
sale probability `S` at `p` clamped to `[a, b]`. For a continuous positive density `f` on
`[a, b]` with `∫_a^b f = 1` it is `1` for `p ≤ a`, `1 - ∫_a^p f` for `a ≤ p ≤ b` and `0` for
`p ≥ b`, the probability of a value above `p`; the density has no atoms, so this is also the
probability of a value at least `p`. -/
noncomputable def saleProb (f : ℝ → ℝ) (a b p : ℝ) : ℝ := survival f a (max a (min b p))

/-- **Triangular domination (Alaei et al. 2019, Lemma 3.1).** Let `R` be the concave revenue
curve of a continuous positive density on `[a, b]` with `0 ≤ a < b`, let `q̄ ∈ [0, 1]` and
`v̄ = R q̄ / q̄`. At every positive price `p`, the regular bidder accepts at least as often as
`Tri(v̄, q̄)`. -/
theorem triSale_le_saleProb (hab : a < b) (ha : 0 ≤ a) (hfc : ContinuousOn f (Icc a b))
    (hfpos : ∀ t ∈ Icc a b, 0 < f t) (hf1 : ∫ t in a..b, f t = 1) {R : ℝ → ℝ}
    (hR : IsDensityRevenueCurve f a b R) (hconc : ConcaveOn ℝ (Icc 0 1) R) {qb : ℝ}
    (hqb : qb ∈ Icc (0 : ℝ) 1) {p : ℝ} (hp : 0 < p) :
    triSale (R qb / qb) qb p ≤ saleProb f a b p := by
  have hR0 : R 0 = 0 := hR.apply_zero hab hf1
  have hR1 : R 1 = a := hR.apply_one hab
  have hclamp : max a (min b p) ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hS0 : 0 ≤ saleProb f a b p := (survival_mem hfc hfpos hf1 hab hclamp).1
  -- `R` is nonnegative on `[0, 1]`
  have hRnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ R x := by
    intro x hx
    have := hconc.2 (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) (sub_nonneg.2 hx.2) hx.1
      (by ring : (1 - x) + x = 1)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hR0, hR1] at this
    nlinarith [hx.1]
  rcases eq_or_lt_of_le hqb.1 with hq0 | hqpos
  · rw [← hq0]; simp only [triSale, mul_zero, zero_div, ite_self]; exact hS0
  set r := R qb with hr
  have hr0 : 0 ≤ r := hRnn qb hqb
  have hvq : R qb / qb * qb = r := div_mul_cancel₀ _ hqpos.ne'
  unfold triSale
  split_ifs with hvp
  · exact hS0
  push Not at hvp
  rw [hvq]
  set x := r / (p * (1 - qb) + r) with hx
  have hd : 0 < p * (1 - qb) + r ∨ p * (1 - qb) + r = 0 := by
    rcases eq_or_lt_of_le (add_nonneg (mul_nonneg hp.le (sub_nonneg.2 hqb.2)) hr0) with h | h
    · exact Or.inr h.symm
    · exact Or.inl h
  rcases hd with hd | hd
  swap
  · rw [hx, hd, div_zero]; exact hS0
  have hx0 : 0 < x ∨ x = 0 := by
    rcases eq_or_lt_of_le hr0 with h | h
    · right; rw [hx, ← h, zero_div]
    · left; exact div_pos h hd
  rcases hx0 with hx0 | hx0
  swap
  · rw [hx0]; exact hS0
  have hx1 : x ≤ 1 := div_le_one_of_le₀ (by nlinarith [mul_nonneg hp.le (sub_nonneg.2 hqb.2)])
    hd.le
  -- `x ≥ q̄`: the price is at most `v̄`
  have hpr : p * qb ≤ r := by
    have := mul_le_mul_of_nonneg_right hvp hqb.1
    rw [hvq] at this; exact this
  have hxq : qb ≤ x := by
    rw [hx, le_div_iff₀ hd]; nlinarith [hqb.2]
  -- concavity on `[q̄, 1]` puts the revenue curve above the price line at `x`
  have hRx : p * x ≤ R x := by
    rcases eq_or_lt_of_le hqb.2 with hq1 | hq1
    · have : x = 1 := le_antisymm hx1 (hq1 ▸ hxq)
      rw [this, ← hq1]; simpa using hpr
    have hpos : 0 < 1 - qb := sub_pos.2 hq1
    set θ := (1 - x) / (1 - qb) with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hx1) hpos.le
    have hθ1 : θ ≤ 1 := div_le_one_of_le₀ (by linarith) hpos.le
    have hcomb : θ * qb + (1 - θ) * 1 = x := by rw [hθ]; field_simp; ring
    have hc := hconc.2 hqb (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) hθ0
      (sub_nonneg.2 hθ1) (by ring : θ + (1 - θ) = 1)
    simp only [smul_eq_mul] at hc
    rw [hcomb, hR1] at hc
    have hθr : θ * r = p * x := by
      rw [hθ, hx]; field_simp; ring
    nlinarith [mul_nonneg (sub_nonneg.2 hθ1) ha]
  -- the value `v` with `S v = x` is at least `p`
  obtain ⟨v, hv, hvx⟩ := surjOn_survival hfc hf1 hab ⟨hx0.le, hx1⟩
  have hRv := hR v hv
  rw [hvx] at hRv
  have hpv : p ≤ v := by
    rw [hRv] at hRx
    exact le_of_mul_le_mul_right hRx hx0
  -- so the clamped price is at most `v`, and the sale probability at least `S v = x`
  have hcv : max a (min b p) ≤ v := max_le hv.1 ((min_le_right _ _).trans hpv)
  have := (survival_strictAntiOn hfc hfpos).antitoneOn hclamp hv hcv
  unfold saleProb
  rw [← hvx]; exact this

/-- **Anonymous pricing is monotone in the acceptance probabilities.** If `0 ≤ p` and
`s i ≤ s' i ≤ 1` for every `i`, then `priceRev s p ≤ priceRev s' p`. Both conditions are
needed: at the price `-1`, raising one acceptance probability from `0` to `1` lowers the value
from `0` to `-1`. -/
theorem priceRev_le_priceRev {κ : Type*} [Fintype κ] {s s' : κ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hss : ∀ i, s i ≤ s' i) (hs' : ∀ i, s' i ≤ 1) :
    priceRev s p ≤ priceRev s' p := by
  unfold priceRev
  refine mul_le_mul_of_nonneg_left ?_ hp
  have : ∏ i, (1 - s' i) ≤ ∏ i, (1 - s i) :=
    Finset.prod_le_prod₀ (fun i _ => sub_nonneg.2 (hs' i)) fun i _ => by linarith [hss i]
  linarith

/-- **Ex ante relaxation versus anonymous pricing, from the triangular program.** Let finitely
many bidders have continuous positive densities `f i` on `[a i, b i]` with `0 ≤ a i`, regular
with revenue curves `R i`. If `c` satisfies `IsTriangularAPBound c` and `M` bounds the
anonymous pricing revenue `p (1 - ∏ i, (1 - saleProb (f i) (a i) (b i) p))` at every positive
price, then `exAnteRevenue R ≤ c M`. -/
theorem exAnteRevenue_le_mul_of_isTriangularAPBound {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {a b : ι → ℝ} (hab : ∀ i, a i < b i) (ha : ∀ i, 0 ≤ a i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    {R : ι → ℝ → ℝ} (hRc : ∀ i, IsDensityRevenueCurve (f i) (a i) (b i) (R i))
    (hconc : ∀ i, ConcaveOn ℝ (Icc 0 1) (R i)) {c : ℝ} (hc : IsTriangularAPBound c) {M : ℝ}
    (hM : ∀ p, 0 < p → priceRev (fun i => saleProb (f i) (a i) (b i) p) p ≤ M) :
    exAnteRevenue R ≤ c * M := by
  classical
  refine exAnteRevenue_le fun q hq => ?_
  set e := Fintype.equivFin ι
  set n := Fintype.card ι
  -- the triangular instance through the points `(q i, R i (q i))`, indexed by `Fin n`
  set vb : Fin n → ℝ := fun k => R (e.symm k) (q (e.symm k)) / q (e.symm k) with hvb
  set qb : Fin n → ℝ := fun k => q (e.symm k) with hqb
  have hqi := hq.mem_Icc
  have hRnn : ∀ i, 0 ≤ R i (q i) := by
    intro i
    have hR0 := (hRc i).apply_zero (hab i) (hf1 i)
    have hR1 := (hRc i).apply_one (hab i)
    have hx := hqi i
    have := (hconc i).2 (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) (sub_nonneg.2 hx.2) hx.1
      (by ring : (1 - q i) + q i = 1)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hR0, hR1] at this
    nlinarith [hx.1, ha i]
  have hvb0 : ∀ k, 0 ≤ vb k := fun k => div_nonneg (hRnn _) (hqi _).1
  have hqb0 : ∀ k, 0 ≤ qb k := fun k => (hqi _).1
  have hsum : ∑ k, qb k = ∑ i, q i := by
    simp only [hqb]; exact e.symm.sum_comp q
  have hobj : ∑ k, vb k * qb k = ∑ i, R i (q i) := by
    have : ∀ i, R i (q i) / q i * q i = R i (q i) := by
      intro i
      rcases eq_or_lt_of_le (hqi i).1 with h | h
      · rw [← h]
        have := (hRc i).apply_zero (hab i) (hf1 i)
        simp [this]
      · field_simp
    simp only [hvb, hqb, this]
    exact e.symm.sum_comp fun i => R i (q i)
  rw [← hobj]
  refine hc n vb qb hvb0 hqb0 (hsum ▸ hq.2) M fun p hp => ?_
  -- each triangular bidder accepts less often than the regular one
  have hdom : ∀ k, triSale (vb k) (qb k) p ≤ saleProb (f (e.symm k)) (a (e.symm k))
      (b (e.symm k)) p := fun k =>
    triSale_le_saleProb (hab _) (ha _) (hfc _) (hfpos _) (hf1 _) (hRc _) (hconc _) (hqi _) hp
  have hle := priceRev_le_priceRev hp.le hdom
    (fun k => (survival_mem (hfc _) (hfpos _) (hf1 _) (hab _)
      ⟨le_max_left _ _, max_le (hab _).le (min_le_left _ _)⟩).2)
  refine hle.trans (le_of_eq_of_le ?_ (hM p hp))
  simp only [priceRev]
  congr 2
  exact e.symm.prod_comp fun i => 1 - saleProb (f i) (a i) (b i) p

/-! ### Lower bounds on the program -/

/-- **A conditional lower bound from two identical bidders.** If `IsTriangularAPBound c`, then
`4/3 ≤ c`. -/
theorem four_thirds_le_of_isTriangularAPBound {c : ℝ} (hc : IsTriangularAPBound c) :
    4 / 3 ≤ c := by
  -- Certificate: the instance `Tri(1, 1/2)`, `Tri(1, 1/2)` has ex ante revenue `1`, and its
  -- anonymous pricing revenue is at most `3/4` at every positive price (checked at the value `1`).
  have hq : ∀ i : Fin 2, (fun _ : Fin 2 => (1 / 2 : ℝ)) i ∈ Icc (0 : ℝ) 1 :=
    fun _ => ⟨by norm_num, by norm_num⟩
  have h := hc 2 (fun _ => 1) (fun _ => 1 / 2) (fun _ => zero_le_one) (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_two]) (3 / 4) fun p hp =>
    triPriceRev_le_of_le_at_values (fun _ => zero_le_one) hq (by norm_num) (fun k => by
      norm_num [triPriceRev, priceRev, triSale, Fin.prod_univ_two]) hp
  norm_num [Fin.sum_univ_two] at h
  linarith

/-- **A conditional lower bound from two bidders.** If `IsTriangularAPBound c` and `0 < ε < 1`,
then `2 - ε ≤ c`. -/
theorem two_sub_le_of_isTriangularAPBound {c : ℝ} (hc : IsTriangularAPBound c) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : 2 - ε ≤ c := by
  -- Certificate, one instance for each real `ε`: `Tri(1/ε, ε)`, `Tri(1, 1 - ε)` has ex ante
  -- revenue `2 - ε`, and its anonymous pricing revenue is at most `1` at every positive price
  -- (checked at the values `1/ε` and `1`).
  set v : Fin 2 → ℝ := ![1 / ε, 1] with hv
  set q : Fin 2 → ℝ := ![ε, 1 - ε] with hq
  have hv0 : ∀ i, 0 ≤ v i := fun i => by fin_cases i <;> norm_num [hv, hε0.le]
  have hq01 : ∀ i, q i ∈ Icc (0 : ℝ) 1 := fun i => by
    fin_cases i <;> simp [hq] <;> constructor <;> linarith
  have hsum : ∑ i, q i ≤ 1 := by simp [hq, Fin.sum_univ_two]
  have hinv : 1 < 1 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hk : ∀ k, triPriceRev v q (v k) ≤ 1 := by
    intro k
    fin_cases k
    · -- price `1/ε`: only the first bidder accepts, with probability `ε`
      simp only [triPriceRev, priceRev, Fin.prod_univ_two, triSale, hv, hq]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, lt_self_iff_false, ↓reduceIte, hinv]
      have hd : 1 / ε * (1 - ε) + 1 / ε * ε = 1 / ε := by ring
      rw [hd]
      field_simp
      nlinarith
    · -- price `1`: revenue at most the price
      simp only [triPriceRev, priceRev]
      have h0 : 0 ≤ ∏ i, (1 - triSale (v i) (q i) (v 1)) :=
        Finset.prod_nonneg fun i _ => sub_nonneg.2 (triSale_mem (hv0 i) (hq01 i) (by
          simp [hv])).2
      simp only [Fin.mk_one, Fin.isValue, hv, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 ⊢
      linarith
  have h := hc 2 v q hv0 (fun i => (hq01 i).1) hsum 1 fun p hp =>
    triPriceRev_le_of_le_at_values hv0 hq01 zero_le_one hk hp
  simp only [hv, hq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one] at h
  have : 1 / ε * ε = 1 := by field_simp
  linarith

/-- **Every valid constant is at least `2`.** If `IsTriangularAPBound c`, then `2 ≤ c`. -/
theorem two_le_of_isTriangularAPBound {c : ℝ} (hc : IsTriangularAPBound c) : 2 ≤ c := by
  -- The limit `ε → 0` of `two_sub_le_of_isTriangularAPBound`; no single instance is used.
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have := two_sub_le_of_isTriangularAPBound hc (ε := min (ε / 2) (1 / 2))
    (by positivity) (by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)])
  linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]

/-- **A conditional lower bound from three bidders.** If `IsTriangularAPBound c`, then
`2.22 < c`. -/
theorem lowerBound_three_of_isTriangularAPBound {c : ℝ} (hc : IsTriangularAPBound c) :
    (222 : ℝ) / 100 < c := by
  -- Certificate: the rational instance `v̄ = (3/5, 18, 43/100)`, `q̄ = (38/100, 2/100, 60/100)`
  -- has ex ante revenue `423/500`, and its anonymous pricing revenue is at most
  -- `M = 1835790099/4831005500` at every positive price (checked at the three values), so
  -- `423/500 ≤ c M`.
  set v : Fin 3 → ℝ := ![3 / 5, 18, 43 / 100] with hv
  set q : Fin 3 → ℝ := ![38 / 100, 2 / 100, 60 / 100] with hq
  have hv0 : ∀ i, 0 ≤ v i := fun i => by fin_cases i <;> simp [hv] <;> norm_num
  have hq01 : ∀ i, q i ∈ Icc (0 : ℝ) 1 := fun i => by
    fin_cases i <;> simp [hq] <;> norm_num
  have hsum : ∑ i, q i ≤ 1 := by simp [hq, Fin.sum_univ_three]; norm_num
  set M : ℝ := 1835790099 / 4831005500
  have hk : ∀ k, triPriceRev v q (v k) ≤ M := by
    intro k
    fin_cases k <;>
      simp [triPriceRev, priceRev, triSale, Fin.prod_univ_three, hv, hq, M] <;> norm_num
  have h := hc 3 v q hv0 (fun i => (hq01 i).1) hsum M fun p hp =>
    triPriceRev_le_of_le_at_values hv0 hq01 (by norm_num [M]) hk hp
  simp [hv, hq, Fin.sum_univ_three, M] at h
  norm_num at h
  linarith

/-- **A conditional lower bound from four bidders.** If `IsTriangularAPBound c`, then
`2.38 < c`. -/
theorem lowerBound_four_of_isTriangularAPBound {c : ℝ} (hc : IsTriangularAPBound c) :
    (238 : ℝ) / 100 < c := by
  -- Certificate: the rational instance `v̄ = (44, 21/5, 41/20, 33/20)`,
  -- `q̄ = (33, 114, 367, 486)/1000` has ex ante revenue `69701/20000`, and its anonymous pricing
  -- revenue is at most `M = 11170831/7657500` at every positive price (checked at the four
  -- values), so `69701/20000 ≤ c M`.
  set v : Fin 4 → ℝ := ![44, 21 / 5, 41 / 20, 33 / 20] with hv
  set q : Fin 4 → ℝ := ![33 / 1000, 114 / 1000, 367 / 1000, 486 / 1000] with hq
  have hv0 : ∀ i, 0 ≤ v i := fun i => by fin_cases i <;> simp [hv] <;> norm_num
  have hq01 : ∀ i, q i ∈ Icc (0 : ℝ) 1 := fun i => by
    fin_cases i <;> simp [hq] <;> norm_num
  have hsum : ∑ i, q i ≤ 1 := by simp [hq, Fin.sum_univ_four]; norm_num
  set M : ℝ := 11170831 / 7657500
  have hk : ∀ k, triPriceRev v q (v k) ≤ M := by
    intro k
    fin_cases k <;>
      simp [triPriceRev, priceRev, triSale, Fin.prod_univ_four, hv, hq, M] <;> norm_num
  have h := hc 4 v q hv0 (fun i => (hq01 i).1) hsum M fun p hp =>
    triPriceRev_le_of_le_at_values hv0 hq01 (by norm_num [M]) hk hp
  simp [hv, hq, Fin.sum_univ_four, M] at h
  norm_num at h
  linarith

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
