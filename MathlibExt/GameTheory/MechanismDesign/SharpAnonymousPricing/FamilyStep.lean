/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.CaseI1Kink
public import MathlibExt.GameTheory.MechanismDesign.HullChop

@[expose] public section

/-! # Keeping the one-step raise inside the compactness family

The compactness lane parametrizes buyer curves as `raiseChop r a c d`. The one-step lemmas raise a
family curve `g = raiseChop r a c d` to `hull g e`. This file shows that the family member with the
raised intercept, `raiseChop r a c' d` for `c' - d ≤ e`, lies pointwise below `hull g e`. Since
anonymous revenue is monotone in the curves (`apCurve_mono`), feasibility of the raised instance
transfers to the family member, whose potential `r₀ + Σ cᵢ` is strictly larger when `c' > c`.

* `apCurve_mono`: pointwise larger curves earn at least as much at every price `p ≥ 0`.
* `le_raiseChop_add`: `r ≤ raiseChop r a c d + d` on `[0, 1]` when `d ≤ hull r c a`.
* `raiseChop_le_hull`: `raiseChop r a c' d ≤ hull (raiseChop r a c d) e` on `[0, 1]`. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-- For `N` curves `rr i, ss i` with `0 ≤ rr i 0`, `rr i q ≤ ss i q` on `[0, 1]`, and `p ≥ 0`,
`apCurve rr p ≤ apCurve ss p`. -/
theorem apCurve_mono {N : ℕ} {rr ss : Fin N → ℝ → ℝ} (h0 : ∀ i, 0 ≤ rr i 0)
    (hle : ∀ i, ∀ q ∈ Icc (0 : ℝ) 1, rr i q ≤ ss i q) {p : ℝ} (hp : 0 ≤ p) :
    apCurve rr p ≤ apCurve ss p := by
  have hs0 : ∀ i, 0 ≤ ss i 0 := fun i => (h0 i).trans (hle i 0 ⟨le_rfl, zero_le_one⟩)
  have hle1 : ∀ i, sellQuantile (ss i) p ≤ 1 := fun i =>
    csSup_le ⟨0, zero_mem_sellSet (hs0 i) p⟩ fun q hq => hq.1.2
  have hmono : ∀ i, sellQuantile (rr i) p ≤ sellQuantile (ss i) p := fun i =>
    sellQuantile_mono (h0 i) (hle i) p
  unfold apCurve
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) hp
  exact Finset.prod_le_prod₀ (fun i _ => by linarith [hle1 i]) fun i _ => by linarith [hmono i]

variable {r : ℝ → ℝ} {a : ℝ}

lemma raiseChop_apply (c d q : ℝ) :
    raiseChop r a c d q = min (hull r c (min q a) - d) ((hull r c a - d) * (1 - q) / (1 - a)) :=
  hullChop_apply r a c d q

section Shape

variable (h : Lemma2Shape r a)
include h

/- `r ≤ raiseChop r a c d + d` on `[0, 1]`. -/
lemma le_raiseChop_add {c d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ hull r c a) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    r x ≤ raiseChop r a c d x + d :=
  le_hullChop_add h.cont h.zero_nonneg h.pos h.lt_one h.mono h.lin hd0 hd hx

/- **The family member with a raised intercept lies below the raised hull.** -/
theorem raiseChop_le_hull {c d c' e : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ hull r c a)
    (hgc : ContinuousOn (raiseChop r a c d) (Icc 0 1)) (he : c' - d ≤ e) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) : raiseChop r a c' d q ≤ hull (raiseChop r a c d) e q :=
  hullChop_le_interceptHull h.cont h.zero_nonneg h.pos h.lt_one h.mono h.lin hd0 hd hgc he hq

end Shape

/-! ## The law-level bridge -/

/-- For `N` curves `rr i` concave and continuous on `[0, 1]` with `0 ≤ rr i 0` and any `p`,
`apRevenueAt (fun i => valueLaw (rr i)) p = apCurve rr p`. -/
theorem apRevenueAt_valueLaw {N : ℕ} {rr : Fin N → ℝ → ℝ} (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i))
    (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1)) (h0 : ∀ i, 0 ≤ rr i 0) (p : ℝ) :
    apRevenueAt (fun i => valueLaw (rr i)) p = apCurve rr p := by
  unfold apRevenueAt apCurve
  simp only [leftCDF_valueLaw (hr _) (hc _) (h0 _)]

/-- For curves `e : ℝ → ℝ` and `rr : Fin n → ℝ → ℝ`, `Fin.cons (valueLaw e) (fun i => valueLaw
(rr i)) = fun j => valueLaw (Fin.cons e rr j)`. -/
lemma cons_valueLaw {n : ℕ} (e : ℝ → ℝ) (rr : Fin n → ℝ → ℝ) :
    (Fin.cons (valueLaw e) (fun i => valueLaw (rr i)) : Fin (n + 1) → Measure ℝ) =
      fun j => valueLaw ((Fin.cons e rr : Fin (n + 1) → ℝ → ℝ) j) := by
  funext j
  refine Fin.cases rfl (fun i => rfl) j

/-- For `b ≥ 0`, `n` curves `rr i` concave and continuous on `[0, 1]` with `0 ≤ rr i 0`, and any
`p`, `apRevenueAt (Fin.cons (equalRevenueLaw b) (fun i => valueLaw (rr i))) p = apCurve
(Fin.cons (fun q => b * (1 - q)) rr) p`. -/
theorem apRevenueAt_cons_equalRevenue {n : ℕ} {rr : Fin n → ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) (p : ℝ) :
    apRevenueAt (Fin.cons (equalRevenueLaw b) (fun i => valueLaw (rr i))) p =
      apCurve (Fin.cons (fun q => b * (1 - q)) rr) p := by
  rw [equalRevenueLaw, cons_valueLaw]
  refine apRevenueAt_valueLaw (fun j => ?_) (fun j => ?_) (fun j => ?_) p
  · exact Fin.cases (equalRevenue_concave b) hr j
  · exact Fin.cases (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) hc j
  · exact Fin.cases (by simp [hb]) h0 j

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
