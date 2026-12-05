/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Parity of the order of vanishing at the centre of a functional equation

Let `F` be an entire function, not identically zero, with `F s = w F (2 - s)` for all `s`, as for
the completed `L`-function `Λ(E, s)` of an elliptic curve over `ℚ` with root number `w`. Then the
order of vanishing `m` of `F` at `s = 1` satisfies `(-1) ^ m = w`
(`Complex.neg_one_pow_analyticOrderNatAt_one_of_functional_equation`): `m` is even when `w = 1`
and odd when `w = -1`. No hypothesis `w = ±1` is needed; it follows.

The proof is local: near the centre `c`, write `F s = (s - c) ^ m g s` with `g c ≠ 0`. The
reflection `s ↦ 2c - s` gives `g s = w (-1) ^ m g (2c - s)` for `s ≠ c`, and letting `s → c`
gives `w (-1) ^ m = 1` (`Complex.neg_one_pow_analyticOrderNatAt_of_reflection`).
-/

@[expose] public section

open Filter Topology

namespace Complex

-- **Local form.** If `F` is analytic of finite order at `c` and `F s = w F (2c - s)` near `c`,
-- then `(-1) ^ m = w` for the order `m` of `F` at `c`.
theorem neg_one_pow_analyticOrderNatAt_of_reflection {F : ℂ → ℂ} {c w : ℂ}
    (hF : AnalyticAt ℂ F c) (hfin : analyticOrderAt F c ≠ ⊤)
    (hFE : ∀ᶠ s in 𝓝 c, F s = w * F (2 * c - s)) :
    (-1 : ℂ) ^ analyticOrderNatAt F c = w := by
  obtain ⟨g, hg, hg0, hfg⟩ := (hF.analyticOrderAt_ne_top).1 hfin
  set m := analyticOrderNatAt F c
  have hr : Tendsto (fun s : ℂ => 2 * c - s) (𝓝 c) (𝓝 c) := by
    have h := (continuous_sub_left (2 * c)).tendsto c
    rwa [show 2 * c - c = c by ring] at h
  have hfg' : ∀ᶠ s in 𝓝 c, F (2 * c - s) = (2 * c - s - c) ^ m • g (2 * c - s) :=
    hr.eventually hfg
  have key : ∀ᶠ s in 𝓝[≠] c, g s = w * (-1) ^ m * g (2 * c - s) := by
    filter_upwards [nhdsWithin_le_nhds (hFE.and (hfg.and hfg')), self_mem_nhdsWithin]
      with s ⟨h1, h2, h3⟩ hs
    rw [h2, h3, smul_eq_mul, smul_eq_mul, show 2 * c - s - c = -(s - c) by ring, neg_pow] at h1
    apply mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.2 hs))
    linear_combination h1
  have t1 : Tendsto g (𝓝[≠] c) (𝓝 (g c)) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun s => w * (-1) ^ m * g (2 * c - s)) (𝓝[≠] c)
      (𝓝 (w * (-1) ^ m * g c)) :=
    ((hg.continuousAt.tendsto.comp hr).const_mul _).mono_left nhdsWithin_le_nhds
  have heq : g c = w * (-1) ^ m * g c := tendsto_nhds_unique_of_eventuallyEq t1 t2 key
  have h1 : w * (-1) ^ m = 1 := by
    apply mul_right_cancel₀ hg0
    linear_combination -heq
  have hsq : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (-(-1 : ℂ) ^ m) * h1 + w * hsq

/-- **Parity of the order of vanishing at the centre of a functional equation.** Let `F` be an
entire function, not identically zero, with `F s = w F (2 - s)` for all `s`, in the convention
`Λ(E, s) = w(E) Λ(E, 2 - s)` of the completed `L`-function of an elliptic curve with root number
`w(E)`. Then the order of vanishing `m` of `F` at `s = 1` satisfies `(-1) ^ m = w`: it is even
when `w = 1` and odd when `w = -1`. -/
theorem neg_one_pow_analyticOrderNatAt_one_of_functional_equation {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hne : ∃ s, F s ≠ 0) {w : ℂ} (hFE : ∀ s, F s = w * F (2 - s)) :
    (-1 : ℂ) ^ analyticOrderNatAt F 1 = w := by
  have han : AnalyticOnNhd ℂ F Set.univ := fun z _ => hF.analyticAt z
  obtain ⟨s₀, hs₀⟩ := hne
  have hfin₀ : analyticOrderAt F s₀ ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    exact fun h => hs₀ h.self_of_nhds
  have hfin : analyticOrderAt F 1 ≠ ⊤ :=
    han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ trivial trivial hfin₀
  refine neg_one_pow_analyticOrderNatAt_of_reflection (hF.analyticAt 1) hfin
    (Eventually.of_forall fun s => ?_)
  rw [mul_one]
  exact hFE s

/-- **Even order exactly when the sign is `1`.** For an entire `F`, not identically zero, with
`F s = w F (2 - s)`, the order of vanishing of `F` at `s = 1` is even if and only if `w = 1`. -/
theorem even_analyticOrderNatAt_one_iff_of_functional_equation {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hne : ∃ s, F s ≠ 0) {w : ℂ} (hFE : ∀ s, F s = w * F (2 - s)) :
    Even (analyticOrderNatAt F 1) ↔ w = 1 := by
  rw [← neg_one_pow_analyticOrderNatAt_one_of_functional_equation hF hne hFE]
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).symm

/-- **Odd order exactly when the sign is `-1`.** For an entire `F`, not identically zero, with
`F s = w F (2 - s)`, the order of vanishing of `F` at `s = 1` is odd if and only if `w = -1`. -/
theorem odd_analyticOrderNatAt_one_iff_of_functional_equation {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hne : ∃ s, F s ≠ 0) {w : ℂ} (hFE : ∀ s, F s = w * F (2 - s)) :
    Odd (analyticOrderNatAt F 1) ↔ w = -1 := by
  rw [← neg_one_pow_analyticOrderNatAt_one_of_functional_equation hF hne hFE]
  exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num)).symm

end Complex
