/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The scalar characteristic equation of a density-dependent age-structured population

Kozlov, Radosavljevic, Tkachev and Wennergren study the age densities `n_k(a, t)` on `N` connected
patches with density-dependent mortality `μ_k n_k (1 + n_k/L_k)`, dispersal and the birth law
`n_k(0, t) = ∫ m_k n_k da`. In the time-independent case the stationary newborn vectors solve a
characteristic equation `ρ = 𝒦 ρ`, and a positive solution exists, is unique, and has all components
positive exactly when the net reproductive map has spectral radius above one.

This module formalizes the scalar mechanism on one patch (`N = 1`, no dispersal):

* `profile`: the age profile `Φ(a; ρ) = ρ E(a)/(1 + ρ G(a))` started from `ρ` newborns, where
  `E' = −μ E` is the survival factor and `G' = μ E/L`; `profile_hasDerivAt` checks that it solves
  the age equation `Φ' = −μ Φ (1 + Φ/L)`, and `profile_zero` that it starts at `ρ`.
* `profile_div_strictAntiOn` and `profile_sublinear`: the per-newborn profile `Φ/ρ` is strictly
  decreasing in `ρ` and `θ Φ(a; ρ) < Φ(a; θ ρ)` for `0 < θ < 1`, pointwise wherever `E, G > 0`
  (nothing is asserted where `G = 0`, including at the birth boundary).
* `tendsto_profile_linearization`: `Φ(a; ε ρ)/ε → ρ E(a)` as `ε → 0`, pointwise. `ρ E(a)` is the
  integrand before multiplication by the fertility `m`; its fertility-weighted integral is `ρ R₀`,
  the scalar reproductive map applied to `ρ`. No exchange of limit and integral is proved.
* `exists_pos_fixed_iff` and `fixed_unique`: for a per-newborn reproduction function `r` that is
  continuous and strictly decreasing on `[0, ∞)` and tends to `0`, the level `r ρ = 1` is crossed
  at a positive `ρ` iff `r 0 > 1`, and the crossing is unique.

In the scalar model the characteristic map is `K ρ = ∫ m Φ(·; ρ) = ρ r(ρ)` for `ρ > 0`, with the
per-newborn function `r(ρ) = ∫ m E/(1 + ρ G)`; a positive fixed point of `K` is a positive crossing
of `r`. It is `r`, not `K`, that should be continuous, strictly decreasing and tend to zero: `K`
itself increases in `ρ` where `E, G > 0`. That this `r` has those properties under the source's
hypotheses, the `N`-patch characteristic equation and its spectral threshold, the large-time
dichotomy, and the periodic and irregular environments are not formalized here and are not stated
as theorems.

## References

* V. Kozlov, S. Radosavljevic, V. G. Tkachev and U. Wennergren, "Persistence analysis of the
  age-structured population model on several patches", arXiv:1608.04492v1 (2016), Section 2,
  Eq. (1), the scalar characteristic display between Eq. (7) and Theorem 1, the paragraph after
  Eq. (7), and Theorem 1.
-/

open Filter Topology

namespace Domains.Biology.Demography.AgeStructuredPatchPersistence

/-- The scalar age profile `Φ(a; ρ) = ρ E(a)/(1 + ρ G(a))` started from `ρ` newborns, where `E` is
the survival factor (`E' = −μ E`, `E 0 = 1`) and `G` accumulates density-dependent loss
(`G' = μ E/L`, `G 0 = 0`).

Derived here: the closed form of the Bernoulli age equation.

Source: V. Kozlov, S. Radosavljevic, V. G. Tkachev and U. Wennergren, "Persistence analysis of the
age-structured population model on several patches", arXiv:1608.04492 (2016), Section 2 (the age
equation `∂ₐ n = −μ n (1 + n/L)` with `n(0) = ρ`). -/
noncomputable def profile (ρ : ℝ) (E G : ℝ → ℝ) (a : ℝ) : ℝ := ρ * E a / (1 + ρ * G a)

/-- The profile starts at `ρ` when `E 0 = 1` and `G 0 = 0`.

Derived here. -/
theorem profile_zero {ρ : ℝ} {E G : ℝ → ℝ} (hE : E 0 = 1) (hG : G 0 = 0) :
    profile ρ E G 0 = ρ := by
  simp [profile, hE, hG]

/-- **The profile solves the age equation.** If `E` and `G` have derivatives `−μ a E a` and
`μ a E a / L a` at `a`, with `L a ≠ 0` and `1 + ρ G a ≠ 0`, then `Φ' = −μ Φ (1 + Φ/L)` at `a`.

Derived here.

Source: V. Kozlov, S. Radosavljevic, V. G. Tkachev and U. Wennergren, arXiv:1608.04492 (2016),
Section 2 (the age equation with density-dependent mortality `μ n (1 + n/L)`). -/
theorem profile_hasDerivAt {ρ a : ℝ} {E G μ L : ℝ → ℝ}
    (hE : HasDerivAt E (-(μ a * E a)) a) (hG : HasDerivAt G (μ a * E a / L a) a)
    (hL : L a ≠ 0) (hden : 1 + ρ * G a ≠ 0) :
    HasDerivAt (profile ρ E G)
      (-(μ a * profile ρ E G a * (1 + profile ρ E G a / L a))) a := by
  have h := HasDerivAt.div (HasDerivAt.const_mul ρ hE)
    (HasDerivAt.const_add 1 (HasDerivAt.const_mul ρ hG)) hden
  refine HasDerivAt.congr_deriv h ?_
  unfold profile
  field_simp
  ring

/-- **The per-newborn profile decreases with the number of newborns.** Where `E a > 0` and
`G a > 0`, `Φ(a; ρ)/ρ = E a/(1 + ρ G a)` is strictly smaller for more newborns.

Derived here. -/
theorem profile_div_strictAntiOn {ρ₁ ρ₂ a : ℝ} {E G : ℝ → ℝ} (hE : 0 < E a) (hG : 0 < G a)
    (h1 : 0 < ρ₁) (h12 : ρ₁ < ρ₂) :
    profile ρ₂ E G a / ρ₂ < profile ρ₁ E G a / ρ₁ := by
  have h2 : 0 < ρ₂ := h1.trans h12
  have e1 : profile ρ₁ E G a / ρ₁ = E a / (1 + ρ₁ * G a) := by
    unfold profile; field_simp
  have e2 : profile ρ₂ E G a / ρ₂ = E a / (1 + ρ₂ * G a) := by
    unfold profile; field_simp
  rw [e1, e2]
  apply div_lt_div_of_pos_left hE (by positivity)
  nlinarith

/-- **Strict sublinearity.** Where `E a > 0` and `G a > 0`, for `ρ > 0` and `0 < θ < 1`,
`θ Φ(a; ρ) < Φ(a; θ ρ)`: density-dependent mortality bites harder at higher densities.

Derived here.

Source: V. Kozlov, S. Radosavljevic, V. G. Tkachev and U. Wennergren, arXiv:1608.04492v1 (2016),
Section 2, Eq. (1) without dispersal, with the scalar characteristic display between Eq. (7) and
Theorem 1 as context. -/
theorem profile_sublinear {ρ θ a : ℝ} {E G : ℝ → ℝ} (hE : 0 < E a) (hG : 0 < G a) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    θ * profile ρ E G a < profile (θ * ρ) E G a := by
  have h := profile_div_strictAntiOn hE hG (mul_pos hθ hρ)
    (show θ * ρ < ρ by nlinarith)
  have hθρ : 0 < θ * ρ := mul_pos hθ hρ
  rw [div_lt_div_iff₀ hρ hθρ] at h
  nlinarith

/-- **The linearization at zero.** `Φ(a; ε ρ)/ε → ρ E(a)` as `ε → 0`, `ε ≠ 0`, pointwise: the
linearized profile is the survival-weighted density `ρ E(a)`, the integrand before multiplication by
the fertility `m`. Its fertility-weighted integral is `ρ R₀`; no exchange of limit and integral is
proved here.

Derived here.

Source: V. Kozlov, S. Radosavljevic, V. G. Tkachev and U. Wennergren, arXiv:1608.04492v1 (2016),
the paragraph after Eq. (7) (the net reproductive map as the linearization at zero). -/
theorem tendsto_profile_linearization (ρ a : ℝ) (E G : ℝ → ℝ) :
    Tendsto (fun ε => profile (ε * ρ) E G a / ε) (𝓝[≠] 0) (𝓝 (ρ * E a)) := by
  have hg : ContinuousAt (fun ε : ℝ => ρ * E a / (1 + ε * ρ * G a)) 0 := by
    apply ContinuousAt.div continuousAt_const
    · exact (continuousAt_const.add ((continuousAt_id.mul continuousAt_const).mul
        continuousAt_const))
    · simp
  have ht := hg.tendsto
  simp only [zero_mul, add_zero, div_one] at ht
  refine (tendsto_nhdsWithin_of_tendsto_nhds ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := hε
  unfold profile
  rw [eq_div_iff hε']
  by_cases hd : 1 + ρ * ε * G a = 0
  · have hd' : 1 + ε * ρ * G a = 0 := by linarith
    simp [hd']
  · have hd' : 1 + ε * ρ * G a ≠ 0 := by intro h; exact hd (by linarith)
    field_simp

/-- **The scalar persistence dichotomy.** Let `r` be a per-newborn reproduction function that is
continuous and strictly decreasing on `[0, ∞)` and tends to `0` at infinity. The level `r ρ = 1` is
crossed at a positive `ρ` iff `r 0 > 1`. A positive crossing of `r` is a positive fixed point of
the characteristic map `K ρ = ρ r ρ`, not a fixed point of `r` itself.

Derived here, as an abstract scalar mechanism, not a formalization of the spectral-radius theorem.
In the scalar model `r ρ = ∫ m E/(1 + ρ G)`, with `r 0 = R₀`; that this `r` has the hypotheses is
not formalized here.

Source: V. Kozlov, S. Radosavljevic, V. G. Tkachev and U. Wennergren, arXiv:1608.04492 (2016),
Theorem 1 (a nontrivial solution of the characteristic equation exists iff the spectral radius of
the net reproductive map exceeds one). -/
theorem exists_pos_fixed_iff {r : ℝ → ℝ} (hc : ContinuousOn r (Set.Ici 0))
    (ha : StrictAntiOn r (Set.Ici 0)) (ht : Tendsto r atTop (𝓝 0)) :
    (∃ ρ, 0 < ρ ∧ r ρ = 1) ↔ 1 < r 0 := by
  constructor
  · rintro ⟨ρ, hρ, h⟩
    have := ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hρ.le) hρ
    linarith
  · intro h0
    obtain ⟨M, hM⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds one_pos))
    set b := max M 1 with hb
    have hb0 : 0 ≤ b := le_trans zero_le_one (le_max_right M 1)
    have hrb : r b < 1 := hM b (le_max_left M 1)
    have hsub : Set.Icc 0 b ⊆ Set.Ici 0 := fun x hx => Set.mem_Ici.mpr hx.1
    obtain ⟨ρ, hρmem, hρ⟩ := intermediate_value_Icc' hb0 (hc.mono hsub)
      (show (1 : ℝ) ∈ Set.Icc (r b) (r 0) from ⟨hrb.le, h0.le⟩)
    refine ⟨ρ, lt_of_le_of_ne hρmem.1 ?_, hρ⟩
    rintro rfl
    linarith

/-- The positive crossing of the per-newborn reproduction level is unique.

Derived here.

Source: V. Kozlov, S. Radosavljevic, V. G. Tkachev and U. Wennergren, arXiv:1608.04492 (2016),
Theorem 1 (uniqueness of the nontrivial solution). -/
theorem fixed_unique {r : ℝ → ℝ} (ha : StrictAntiOn r (Set.Ici 0)) {ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ ρ₁)
    (h2 : 0 ≤ ρ₂) (e1 : r ρ₁ = 1) (e2 : r ρ₂ = 1) : ρ₁ = ρ₂ :=
  ha.injOn (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr h2) (e1.trans e2.symm)

end Domains.Biology.Demography.AgeStructuredPatchPersistence
