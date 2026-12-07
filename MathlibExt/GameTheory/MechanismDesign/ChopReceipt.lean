/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPrice
public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveTransform
import MathlibExt.GameTheory.MechanismDesign.ChopFeasibility
import MathlibExt.GameTheory.MechanismDesign.EqualRevenueAnonymousPricing

@[expose] public section

/-! # Lemma 6 for an instance: chopping one buyer keeps anonymous pricing feasible

Independent buyers: a special buyer and buyers `i` with the value laws `valueLaw rᵢ` of curves
continuous and concave on `[0, 1]` with `rᵢ(0) ≥ 0`. Buyer `k` has the shape of Lemma 2 (also
nondecreasing on `[0, a]` and linear from `(a, r_k(a))` to `(1, 0)`, `0 < a < 1`).

`integral_anonymousReceipt_cons_chop_le`: let the special buyers `μ₀` and `ν₀` have left CDFs
`p/(p + b)` and `p/(p + (b + r_k(0)))` at a price `p > 1`, with `b ≥ 0` and
`r_k(a) - r_k(0) ≤ a (1 + b)`. Moving the endpoint revenue `r_k(0)` of buyer `k` to the special
buyer and replacing `r_k` by its chop `chop r_k a` does not raise the expected receipt of `p`.
`integral_anonymousReceipt_cons_chop_le_one` is the resulting feasibility statement for all prices
`p > 1`, with the special CDFs assumed at those prices only. The receipts come from the closed form
`integral_anonymousReceipt_cons_valueLaw`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, proof of Lemma 6 and Appendix C.1. The proof there assumes
`∂₊r_k(0) ≤ 1 + r₀(0)`, which for a concave curve implies the chord bound used here. Lemma 6 (the
existence of a worst-case instance with `∂₊rᵢ(0) > 1 + r₀(0)`) and the claim that the chop keeps
the optimal revenue are not formalized; only finite prices `p > 1` are covered.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- **The chop comparison at one finite price.** Let `n + 1` independent buyers have probability
laws: a special
buyer `μ₀` and buyers `i + 1` with `valueLaw (rr i)`, each `rr i` continuous and concave on
`[0, 1]` with `rr i 0 ≥ 0`. Let buyer `k`'s curve be nondecreasing on `[0, a]` and linear from
`(a, rr k a)` to `(1, 0)`, `0 < a < 1`, with `rr k a - rr k 0 ≤ a (1 + b)` for some `b ≥ 0`. Fix
one price `p > 1` and assume, at this price only, the left CDFs `μ₀((-∞, p)) = p / (p + b)` and
`ν₀((-∞, p)) = p / (p + (b + rr k 0))` of a second special law `ν₀`. Then the instance with `ν₀`
and buyer `k`'s curve replaced by `chop (rr k) a` (its endpoint revenue `rr k 0` removed) earns at
`p` at most what the original instance earns. The endpoint revenue `rr k 0` is a revenue scale of
the new special buyer's CDF in addition to `b`, not a probability mass. Both special laws
are probability measures.

Source: Jin, Lu, Qi, Tang and Xiao, "Tight approximation ratio of anonymous pricing",
arXiv:1811.00763v1, proof of Lemma 6 (the feasibility step, Appendix C.1). The proof there assumes
`∂₊r_k(0) ≤ 1 + r₀(0)`; for a concave curve this implies the chord bound
`(rr k a - rr k 0)/a ≤ 1 + b` assumed here. Only this receipt comparison at one finite price is
proved, not that the optimal auction's revenue is unchanged by the chop. -/
theorem integral_anonymousReceipt_cons_chop_le {n : ℕ} (μ₀ ν₀ : Measure ℝ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] {rr : Fin n → ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i))
    (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1)) (h0 : ∀ i, 0 ≤ rr i 0) {k : Fin n} {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hmono : MonotoneOn (rr k) (Icc 0 a))
    (hlin : ∀ q ∈ Icc a 1, rr k q = rr k a * (1 - q) / (1 - a))
    (hslope : rr k a - rr k 0 ≤ a * (1 + b)) {p : ℝ} (hp : 1 < p)
    (hF₀ : μ₀.real (Iio p) = p / (p + b)) (hG₀ : ν₀.real (Iio p) = p / (p + (b + rr k 0))) :
    ∫ v, anonymousReceipt p v ∂Measure.pi
        (Fin.cons ν₀ fun i => valueLaw (Function.update rr k (chop (rr k) a) i) :
          Fin (n + 1) → Measure ℝ) ≤
      ∫ v, anonymousReceipt p v ∂Measure.pi
        (Fin.cons μ₀ fun i => valueLaw (rr i) : Fin (n + 1) → Measure ℝ) := by
  have hs : ∀ i, ConcaveOn ℝ (Icc 0 1) (Function.update rr k (chop (rr k) a) i) := by
    intro i
    by_cases hik : i = k
    · subst hik; rw [Function.update_self]
      exact concaveOn_chop (hr i) ha0.le ha1 hmono
    · rw [Function.update_of_ne hik]; exact hr i
  have hsc : ∀ i, ContinuousOn (Function.update rr k (chop (rr k) a) i) (Icc 0 1) := by
    intro i
    by_cases hik : i = k
    · subst hik; rw [Function.update_self]
      exact continuousOn_chop (hc i) ha0.le ha1.le
    · rw [Function.update_of_ne hik]; exact hc i
  have hs0 : ∀ i, 0 ≤ Function.update rr k (chop (rr k) a) i 0 := by
    intro i
    by_cases hik : i = k
    · subst hik; rw [Function.update_self, chop_zero (hr i) ha0.le ha1 hmono]
    · rw [Function.update_of_ne hik]; exact h0 i
  rw [integral_anonymousReceipt_cons_valueLaw ν₀ _ hs hsc hs0,
    integral_anonymousReceipt_cons_valueLaw μ₀ _ hr hc h0, hF₀, hG₀]
  have hp0 : 0 < p := by linarith
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun i => 1 - sellQuantile (rr i) p) (Finset.mem_univ k),
    Function.update_self]
  have hG : ∏ i ∈ Finset.univ.erase k,
      (1 - sellQuantile (Function.update rr k (chop (rr k) a) i) p) =
        ∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (rr i) p) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hG]
  have hGm : 0 ≤ ∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (rr i) p) :=
    Finset.prod_nonneg fun i _ => by linarith [(sellQuantile_mem (hc i) (h0 i) p).1.2]
  have key := chop_feasible (hr k) (hc k) (h0 k) ha0 ha1 hmono hlin hb hslope hp
  have := mul_le_mul_of_nonneg_right key hGm
  rw [mul_assoc, mul_assoc] at this
  nlinarith

/-- **Feasibility after a chop at finite prices above one.** Let `μ₀` and `ν₀` be probability laws
for the special buyer before and after the change. Its `n` independent companions have
laws `valueLaw (rr i)`, each `rr i` continuous and concave on
`[0, 1]` with `rr i 0 ≥ 0`; let buyer `k`'s curve be nondecreasing on `[0, a]` and linear from
`(a, rr k a)` to `(1, 0)`, `0 < a < 1`, with `rr k a - rr k 0 ≤ a (1 + b)`, `b ≥ 0`. Assume
`μ₀((-∞, p)) = p / (p + b)` and `ν₀((-∞, p)) = p / (p + (b + rr k 0))` at every price `p > 1`. If
the original instance earns at most `1` at every price `p > 1`, then so does the instance with `ν₀`
and the chopped curve `chop (rr k) a`.

Source: Jin, Lu, Qi, Tang and Xiao, "Tight approximation ratio of anonymous pricing",
arXiv:1811.00763v1, proof of Lemma 6, the feasibility part for finite prices `p ∈ (1, ∞)` (the
paper also covers `p = ∞`), with the chord condition, which the paper's `∂₊r_k(0) ≤ 1 + r₀(0)`
implies for concave curves. Lemma 6 itself (a worst-case instance with `∂₊rᵢ(0) > 1 + r₀(0)`
exists) is not proved here, nor that the optimal auction's revenue is unchanged, nor that a finite
price attains or approaches `1`. -/
theorem integral_anonymousReceipt_cons_chop_le_one {n : ℕ} (μ₀ ν₀ : Measure ℝ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] {rr : Fin n → ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i))
    (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1)) (h0 : ∀ i, 0 ≤ rr i 0) {k : Fin n} {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hmono : MonotoneOn (rr k) (Icc 0 a))
    (hlin : ∀ q ∈ Icc a 1, rr k q = rr k a * (1 - q) / (1 - a))
    (hslope : rr k a - rr k 0 ≤ a * (1 + b))
    (hF₀ : ∀ p, 1 < p → μ₀.real (Iio p) = p / (p + b))
    (hG₀ : ∀ p, 1 < p → ν₀.real (Iio p) = p / (p + (b + rr k 0)))
    (hfeas : ∀ p, 1 < p → ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons μ₀ fun i => valueLaw (rr i) : Fin (n + 1) → Measure ℝ) ≤ 1) :
    ∀ p, 1 < p → ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons ν₀ fun i => valueLaw (Function.update rr k (chop (rr k) a) i) :
        Fin (n + 1) → Measure ℝ) ≤ 1 := fun p hp =>
  (integral_anonymousReceipt_cons_chop_le μ₀ ν₀ hb hr hc h0 ha0 ha1 hmono hlin hslope hp
    (hF₀ p hp) (hG₀ p hp)).trans (hfeas p hp)

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
