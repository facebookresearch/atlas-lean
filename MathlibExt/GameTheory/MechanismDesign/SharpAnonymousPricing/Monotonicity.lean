/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Lemma8Select
public import MathlibExt.GameTheory.MechanismDesign.VirtualObjectiveMonotone

@[expose] public section

/-! # The virtual objective is monotone in each revenue curve

JQ's Case I.1 reduction (and Lemma 2) raise a buyer's revenue curve pointwise and conclude that
"the revenue from OPT can never decrease" (optimal revenue is monotone under first-order stochastic
dominance). This file proves the corresponding statement for the virtual objective `Ψ` directly,
without Fact 1:

* `threshold_identity`: for a continuous concave curve and any `y`,
  `r(0) + ∫_{(y,∞)} Pr[Φ ≥ x] dx = max_q (r(q) - y q)` (Main Lemma 4 for `r - y·id`; for `y < 0`
  a derived extension, not a statement of the source);
* `mixture_mono`: for `P` monotone with values in `[0, 1]`,
  `r(0) + ∫_{(0,∞)} P(x) Pr[Φ ≥ x] dx` is monotone under pointwise domination of curves (a layer
  cake over the levels of `P` reduces it to the threshold identity);
* `virtualObjective_mono`: replacing one buyer's curve by a pointwise larger continuous concave
  curve does not lower `Ψ = r₀ + Σ rᵢ(0) + ∫_{(0,∞)} (1 - ∏ᵢ (1 - Pr[Φᵢ ≥ x])) dx`.

The statements are wrappers of the public `VirtualObjectiveMonotone`. The elementary helpers
`rightSlope_sub_linear`, `concaveOn_sub_linear` and `exists_maximizer_sub_linear` are kept here for
`TailorCutoff`; the public module has private copies. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

variable {r : ℝ → ℝ}

/-- For `r` concave on `[0, 1]`, real `y`, and `u ∈ (0, 1)`, `rightSlope (fun q => r q - y * q)
u = rightSlope r u - y`. -/
theorem rightSlope_sub_linear (hr : ConcaveOn ℝ (Icc 0 1) r) (y : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    rightSlope (fun q => r q - y * q) u = rightSlope r u - y := by
  have h := SingleItemPricing.hasDerivWithinAt_rightSlope
    (hr.subset Ioc_subset_Icc_self (convex_Ioc 0 1)) hu
  have h2 : HasDerivWithinAt (fun q => r q - y * q) (rightSlope r u - y * 1) (Ioi u) u :=
    h.sub ((hasDerivWithinAt_id u (Ioi u)).const_mul y)
  rw [mul_one] at h2
  exact h2.derivWithin (uniqueDiffWithinAt_Ioi u)

/-- For `r` concave on `[0, 1]` and any real `y`, `q ↦ r q - y * q` is concave on `[0, 1]`. -/
theorem concaveOn_sub_linear (hr : ConcaveOn ℝ (Icc 0 1) r) (y : ℝ) :
    ConcaveOn ℝ (Icc 0 1) (fun q => r q - y * q) :=
  ⟨convex_Icc 0 1, fun a ha b hb s t hs ht hst => by
    have h := hr.2 ha hb hs ht hst
    simp only [smul_eq_mul] at h ⊢
    have e : s * (y * a) + t * (y * b) = y * (s * a + t * b) := by ring
    nlinarith⟩

/-- For `r` continuous on `[0, 1]` and any real `y`, there exists `q ∈ [0, 1]` maximizing `x ↦ r
x - y * x` over `[0, 1]`. -/
theorem exists_maximizer_sub_linear (hc : ContinuousOn r (Icc 0 1)) (y : ℝ) :
    ∃ q ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, r x - y * x ≤ r q - y * q := by
  obtain ⟨q, hq, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (hc.sub (continuousOn_const.mul continuousOn_id) : ContinuousOn (fun x => r x - y * x) _)
  exact ⟨q, hq, fun x hx => hm hx⟩

/- `r(0) + ∫_{(y,∞)} Pr[Φ ≥ x] dx = r(q) - y q` for a maximizer `q` of `r - y·id`, any `y`. -/
theorem threshold_identity (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) {y : ℝ}
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x - y * x ≤ r q - y * q) :
    r 0 + ∫ x in Ioi y, vTail r x = r q - y * q :=
  add_setIntegral_virtualLaw_real_Ici_eq_sub hr hc hq hmax

/- The threshold quantity is monotone under pointwise domination. -/
theorem threshold_mono {s : ℝ → ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hs : ConcaveOn ℝ (Icc 0 1) s) (hsc : ContinuousOn s (Icc 0 1))
    (hle : ∀ q ∈ Icc (0 : ℝ) 1, r q ≤ s q) (y : ℝ) :
    r 0 + ∫ x in Ioi y, vTail r x ≤ s 0 + ∫ x in Ioi y, vTail s x :=
  add_setIntegral_virtualLaw_real_Ici_mono hr hc hs hsc hle y

/- **Monotonicity of a mixed threshold functional.** -/
theorem mixture_mono {s : ℝ → ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hs : ConcaveOn ℝ (Icc 0 1) s) (hsc : ContinuousOn s (Icc 0 1))
    (hle : ∀ q ∈ Icc (0 : ℝ) 1, r q ≤ s q) {P : ℝ → ℝ} (hP : Monotone P)
    (hP01 : ∀ x, P x ∈ Icc (0 : ℝ) 1) :
    r 0 + ∫ x in Ioi 0, P x * vTail r x ≤ s 0 + ∫ x in Ioi 0, P x * vTail s x :=
  add_integral_mul_virtualLaw_real_Ici_mono hr hc hs hsc hle hP hP01

/-- **Pointwise monotonicity of the virtual objective in each buyer curve.** For `n` curves `r
i` concave and continuous on `[0, 1]`, index `k : Fin n`, a concave continuous curve `s` on `[0,
1]` with `r k q ≤ s q` for all `q ∈ [0, 1]`, and any real `r₀`, `virtualObjective r₀ r ≤
virtualObjective r₀ (Function.update r k s)`. -/
theorem virtualObjective_mono {n : ℕ} {r : Fin n → ℝ → ℝ} (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i))
    (hc : ∀ i, ContinuousOn (r i) (Icc 0 1)) (k : Fin n) {s : ℝ → ℝ}
    (hs : ConcaveOn ℝ (Icc 0 1) s) (hsc : ContinuousOn s (Icc 0 1))
    (hle : ∀ q ∈ Icc (0 : ℝ) 1, r k q ≤ s q) (r₀ : ℝ) :
    virtualObjective r₀ r ≤ virtualObjective r₀ (Function.update r k s) := by
  have h := sum_add_integral_virtualLaw_le_update hr hc k hs hsc hle
  unfold virtualObjective vTail
  linarith

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
