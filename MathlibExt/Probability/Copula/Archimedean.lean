/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Archimedean copulas and their conditional distribution functions

An Archimedean copula has the form `C(u, v) = ψ^{[-1]}(ψ(u) + ψ(v))` for a generator `ψ`, a
continuous, strictly decreasing function on `(0, 1]` with `ψ(1) = 0`, whose limit `ψ(0)` at `0`
may be finite or `+∞`, and its pseudo-inverse `ψ^{[-1]}`, which is the inverse of `ψ` below `ψ(0)`
and `0` from `ψ(0)` on. Here the generator is a real function read on `(0, 1]` only, and
`ψ(u) + ψ(v) < ψ(0)` is written as `ψ(u) + ψ(v) < ψ(w)` for some `w ∈ (0, 1]`.

Differentiating `ψ(C(u, v)) = ψ(u) + ψ(v)` gives the conditional distribution functions
`∂C/∂u (u, v) = ψ'(u) / ψ'(C(u, v))` and `∂C/∂v (u, v) = ψ'(v) / ψ'(C(u, v))`, at points with
`ψ(u) + ψ(v) < ψ(0)` where the derivatives exist and `ψ'(C(u, v)) ≠ 0`. Convexity of `ψ`, which
makes `C` a copula, plays no role in this formula and is not assumed.

## Main definitions

* `generatorPseudoInv ψ s = sup {t ∈ (0, 1] | s ≤ ψ t}`: the pseudo-inverse of a generator.
* `archimedeanCopula ψ u v = ψ^{[-1]}(ψ u + ψ v)` for `u, v > 0`, and `0` otherwise.

## Main results

* `generator_archimedeanCopula`: `ψ(C(u, v)) = ψ(u) + ψ(v)` when `ψ(u) + ψ(v) < ψ(0)`.
* `archimedeanCopula_comm`: `C(u, v) = C(v, u)`.
* `hasDerivAt_archimedeanCopula`: the two conditional distribution functions above.

## References

* C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*, Biometrika 110
  (2023), <https://doi.org/10.1093/biomet/asac067>, Section 3, equation (3.1) and the formulas for
  `h_{T|C}` and `h_{C|T}` after it; checked against the open-access preprint arXiv:2104.06872.
-/

@[expose] public section

namespace MathlibExt.Probability

open Set Filter Topology

/-- **Pseudo-inverse of an Archimedean generator.** For `ψ : ℝ → ℝ`, read on `(0, 1]`,
`generatorPseudoInv ψ s` is the supremum of `{t ∈ (0, 1] | s ≤ ψ t}`, with the convention that the
supremum of the empty set is `0` (`Real.sSup_empty`).

Source: C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*,
Biometrika 110 (2023), Section 3, define the pseudo-inverse by `ψ^{[-1]}(t) = ψ^{-1}(t)` for
`0 ≤ t ≤ ψ(0)` and `ψ^{[-1]}(t) = 0` for `t ≥ ψ(0)`; writing it as a supremum is original to this
formalization. -/
noncomputable def generatorPseudoInv (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  sSup {t ∈ Ioc (0 : ℝ) 1 | s ≤ ψ t}

/-- **Archimedean copula.** For a generator `ψ : ℝ → ℝ`, read on `(0, 1]`,
`archimedeanCopula ψ u v = ψ^{[-1]}(ψ u + ψ v)` (`generatorPseudoInv`) when `u > 0` and `v > 0`,
and `0` otherwise, the value `ψ^{[-1]}(ψ(0) + ψ(v))` of the formula at `u = 0`, where `ψ(0)` may be
`+∞`.

Source: C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*,
Biometrika 110 (2023), Section 3, equation (3.1); the value `0` off `(0, ∞)²` is original to this
formalization. -/
noncomputable def archimedeanCopula (ψ : ℝ → ℝ) (u v : ℝ) : ℝ :=
  if 0 < u ∧ 0 < v then generatorPseudoInv ψ (ψ u + ψ v) else 0

variable {ψ : ℝ → ℝ}

-- Below `ψ(w)` and above `ψ(1)`, the pseudo-inverse of a continuous strictly decreasing generator
-- inverts it, with values in `[w, 1]`.
theorem generatorPseudoInv_spec (hcont : ContinuousOn ψ (Ioc 0 1)) (hanti : StrictAntiOn ψ (Ioc 0 1))
    {w s : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) (hs1 : ψ 1 ≤ s) (hsw : s ≤ ψ w) :
    generatorPseudoInv ψ s ∈ Icc w 1 ∧ ψ (generatorPseudoInv ψ s) = s := by
  have hsub : Icc w 1 ⊆ Ioc 0 1 := fun x hx => ⟨hw.1.trans_le hx.1, hx.2⟩
  obtain ⟨x, hx, hψx⟩ := intermediate_value_Icc' hw.2 (hcont.mono hsub) ⟨hs1, hsw⟩
  have hx' : x ∈ Ioc (0 : ℝ) 1 := hsub hx
  have hset : {t ∈ Ioc (0 : ℝ) 1 | s ≤ ψ t} = Ioc 0 x := by
    ext t
    simp only [mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨ht, hst⟩
      refine ⟨ht.1, ?_⟩
      by_contra hlt
      exact absurd (hanti hx' ht (lt_of_not_ge hlt)) (not_lt.2 (hψx ▸ hst))
    · rintro ⟨ht0, htx⟩
      exact ⟨⟨ht0, htx.trans hx'.2⟩, hψx ▸ hanti.antitoneOn ⟨ht0, htx.trans hx'.2⟩ hx' htx⟩
  have hg : generatorPseudoInv ψ s = x := by
    rw [generatorPseudoInv, hset, csSup_Ioc hx'.1]
  rw [hg]
  exact ⟨hx, hψx⟩

-- The Archimedean copula is symmetric.
theorem archimedeanCopula_comm (ψ : ℝ → ℝ) (u v : ℝ) :
    archimedeanCopula ψ u v = archimedeanCopula ψ v u := by
  simp only [archimedeanCopula, and_comm, add_comm]

/-- **The generator inverts the Archimedean copula below `ψ(0)`.** Let `ψ : ℝ → ℝ` be continuous
and strictly decreasing on `(0, 1]` with `ψ(1) = 0`, and let `u, v ∈ (0, 1]` satisfy
`ψ(u) + ψ(v) < ψ(0)`, that is `ψ(u) + ψ(v) < ψ(w)` for some `w ∈ (0, 1]`. Then
`C(u, v) = ψ^{[-1]}(ψ(u) + ψ(v))` lies in `(0, 1]` and `ψ(C(u, v)) = ψ(u) + ψ(v)`: on this region
`C(u, v) = ψ^{-1}(ψ(u) + ψ(v))`.

Source: C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*,
Biometrika 110 (2023), Section 3, the definition of the pseudo-inverse after equation (3.1). -/
theorem generator_archimedeanCopula (hcont : ContinuousOn ψ (Ioc 0 1))
    (hanti : StrictAntiOn ψ (Ioc 0 1)) (h1 : ψ 1 = 0) {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (hv : v ∈ Ioc (0 : ℝ) 1) (hlt : ∃ w ∈ Ioc (0 : ℝ) 1, ψ u + ψ v < ψ w) :
    archimedeanCopula ψ u v ∈ Ioc (0 : ℝ) 1 ∧ ψ (archimedeanCopula ψ u v) = ψ u + ψ v := by
  obtain ⟨w, hw, hlt⟩ := hlt
  have hu0 : 0 ≤ ψ u := h1 ▸ hanti.antitoneOn hu ⟨zero_lt_one, le_rfl⟩ hu.2
  have hv0 : 0 ≤ ψ v := h1 ▸ hanti.antitoneOn hv ⟨zero_lt_one, le_rfl⟩ hv.2
  have h := generatorPseudoInv_spec hcont hanti hw (by linarith) hlt.le
  simp only [archimedeanCopula, hu.1, hv.1, and_self, ↓reduceIte]
  exact ⟨⟨hw.1.trans_le h.1.1, h.1.2⟩, h.2⟩

-- The first partial derivative of an Archimedean copula.
private theorem hasDerivAt_archimedeanCopula_left (hcont : ContinuousOn ψ (Ioc 0 1))
    (hanti : StrictAntiOn ψ (Ioc 0 1)) (h1 : ψ 1 = 0) {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioc (0 : ℝ) 1) (hlt : ∃ w ∈ Ioc (0 : ℝ) 1, ψ u + ψ v < ψ w) {ψu ψc : ℝ}
    (hψu : HasDerivAt ψ ψu u) (hψc : HasDerivAt ψ ψc (archimedeanCopula ψ u v)) (hψc0 : ψc ≠ 0) :
    HasDerivAt (fun u' => archimedeanCopula ψ u' v) (ψu / ψc) u := by
  obtain ⟨w, hw, hltw⟩ := hlt
  set g := generatorPseudoInv ψ
  set s₀ := ψ u + ψ v
  have hu' : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  have hψu_pos : 0 < ψ u := h1 ▸ hanti hu' ⟨zero_lt_one, le_rfl⟩ hu.2
  have hψv0 : 0 ≤ ψ v := h1 ▸ hanti.antitoneOn hv ⟨zero_lt_one, le_rfl⟩ hv.2
  have hs₀ : s₀ ∈ Ioo 0 (ψ w) := ⟨by positivity, hltw⟩
  -- On `(0, ψ w)` the pseudo-inverse is a right inverse of `ψ`, with values in `[w, 1]`.
  have hspec : ∀ s ∈ Ioo 0 (ψ w), g s ∈ Icc w 1 ∧ ψ (g s) = s := fun s hs =>
    generatorPseudoInv_spec hcont hanti hw (h1 ▸ hs.1.le) hs.2.le
  have hnhds : Ioo 0 (ψ w) ∈ 𝓝 s₀ := Ioo_mem_nhds hs₀.1 hs₀.2
  -- `g` is antitone on `(0, ψ w)`.
  have hanti_g : AntitoneOn g (Ioo 0 (ψ w)) := by
    intro s hs t ht hst
    by_contra hlt
    have hgs := hspec s hs
    have hgt := hspec t ht
    have := hanti ⟨hw.1.trans_le hgs.1.1, hgs.1.2⟩ ⟨hw.1.trans_le hgt.1.1, hgt.1.2⟩
      (lt_of_not_ge hlt)
    rw [hgs.2, hgt.2] at this
    exact absurd hst (not_le.2 this)
  -- The image of `(0, ψ w)` under `g` contains the open interval `(w, 1)`.
  have himage : Ioo w 1 ⊆ g '' Ioo 0 (ψ w) := by
    intro x hx
    have hx' : x ∈ Ioc (0 : ℝ) 1 := ⟨hw.1.trans hx.1, hx.2.le⟩
    have hψx : ψ x ∈ Ioo 0 (ψ w) :=
      ⟨h1 ▸ hanti hx' ⟨zero_lt_one, le_rfl⟩ hx.2, hanti hw hx' hx.1⟩
    refine ⟨ψ x, hψx, ?_⟩
    have hgx := hspec (ψ x) hψx
    exact hanti.injOn ⟨hw.1.trans_le hgx.1.1, hgx.1.2⟩ hx' hgx.2
  -- `g s₀ ∈ (w, 1)`.
  have hg₀ : g s₀ ∈ Ioo w 1 := by
    have h₀ := hspec s₀ hs₀
    have hc : g s₀ ∈ Ioc (0 : ℝ) 1 := ⟨hw.1.trans_le h₀.1.1, h₀.1.2⟩
    refine ⟨lt_of_le_of_ne h₀.1.1 fun h => ?_, lt_of_le_of_ne h₀.1.2 fun h => ?_⟩
    · rw [← h] at h₀
      exact absurd h₀.2 hltw.ne'
    · rw [h, h1] at h₀
      exact absurd h₀.2 hs₀.1.ne
  have hcontg : ContinuousAt g s₀ := by
    have hneg : MonotoneOn (fun s => -g s) (Ioo 0 (ψ w)) := fun s hs t ht hst =>
      neg_le_neg (hanti_g hs ht hst)
    have himg : (fun s => -g s) '' Ioo 0 (ψ w) ∈ 𝓝 (-g s₀) := by
      refine mem_of_superset (Ioo_mem_nhds (a := -1) (b := -w) (by linarith [hg₀.2])
        (by linarith [hg₀.1])) ?_
      intro y hy
      obtain ⟨s, hs, hsy⟩ := himage (show -y ∈ Ioo w 1 from ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      exact ⟨s, hs, by simp [hsy]⟩
    have := (continuousAt_of_monotoneOn_of_image_mem_nhds hneg hnhds himg).neg
    simpa using this
  have hC : archimedeanCopula ψ u v = g s₀ := by
    simp only [archimedeanCopula, hu.1, hv.1, and_self, ↓reduceIte, g, s₀]
  have hg : HasDerivAt g ψc⁻¹ s₀ := by
    refine HasDerivAt.of_local_left_inverse hcontg (hC ▸ hψc) hψc0 ?_
    filter_upwards [hnhds] with s hs using (hspec s hs).2
  have hcomp : HasDerivAt (g ∘ fun u' => ψ u' + ψ v) (ψc⁻¹ * ψu) u :=
    hg.comp u (hψu.add_const (ψ v))
  rw [div_eq_inv_mul]
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu.1] with u' (hu' : 0 < u')
  simp only [archimedeanCopula, hu', hv.1, and_self, ↓reduceIte, Function.comp_apply, g]

/-- **Conditional distribution functions of an Archimedean copula.** Let `ψ : ℝ → ℝ` be continuous
and strictly decreasing on `(0, 1]` with `ψ(1) = 0`, and let `C(u, v) = ψ^{[-1]}(ψ(u) + ψ(v))` be
the Archimedean copula of `ψ` (`archimedeanCopula`). Let `u, v ∈ (0, 1)` satisfy
`ψ(u) + ψ(v) < ψ(0)`, that is `ψ(u) + ψ(v) < ψ(w)` for some `w ∈ (0, 1]`; then
`ψ(C(u, v)) = ψ(u) + ψ(v)` (`generator_archimedeanCopula`). If `ψ` is differentiable at `u` and at
`C(u, v)` with `ψ'(C(u, v)) ≠ 0`, then `u' ↦ C(u', v)` is differentiable at `u` with derivative
`h_{C|T}(v | u) = ψ'(u) / ψ'(C(u, v))`; symmetrically, if `ψ` is differentiable at `v` and at
`C(u, v)` with `ψ'(C(u, v)) ≠ 0`, then `v' ↦ C(u, v')` is differentiable at `v` with derivative
`h_{T|C}(u | v) = ψ'(v) / ψ'(C(u, v))`. No convexity of `ψ` is assumed.

Source: C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*,
Biometrika 110 (2023), Section 3, the formulas for `h_{T|C}` and `h_{C|T}` after equation (3.1),
stated there for `0 < u, v < 1` where the derivatives and inverses exist; the differentiability
of `C` and the explicit conditions are original to this formalization. -/
theorem hasDerivAt_archimedeanCopula (hcont : ContinuousOn ψ (Ioc 0 1))
    (hanti : StrictAntiOn ψ (Ioc 0 1)) (h1 : ψ 1 = 0) {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hlt : ∃ w ∈ Ioc (0 : ℝ) 1, ψ u + ψ v < ψ w) :
    (DifferentiableAt ℝ ψ u → DifferentiableAt ℝ ψ (archimedeanCopula ψ u v) →
        deriv ψ (archimedeanCopula ψ u v) ≠ 0 →
        HasDerivAt (fun u' => archimedeanCopula ψ u' v)
          (deriv ψ u / deriv ψ (archimedeanCopula ψ u v)) u) ∧
      (DifferentiableAt ℝ ψ v → DifferentiableAt ℝ ψ (archimedeanCopula ψ u v) →
        deriv ψ (archimedeanCopula ψ u v) ≠ 0 →
        HasDerivAt (fun v' => archimedeanCopula ψ u v')
          (deriv ψ v / deriv ψ (archimedeanCopula ψ u v)) v) := by
  refine ⟨fun hdu hdc hc0 => hasDerivAt_archimedeanCopula_left hcont hanti h1 hu
    ⟨hv.1, hv.2.le⟩ hlt hdu.hasDerivAt hdc.hasDerivAt hc0, fun hdv hdc hc0 => ?_⟩
  have hlt' : ∃ w ∈ Ioc (0 : ℝ) 1, ψ v + ψ u < ψ w := by
    obtain ⟨w, hw, h⟩ := hlt
    exact ⟨w, hw, by linarith⟩
  have hfun : (fun v' => archimedeanCopula ψ u v') = fun v' => archimedeanCopula ψ v' u := by
    funext v'
    exact archimedeanCopula_comm ψ u v'
  have hc : archimedeanCopula ψ u v = archimedeanCopula ψ v u := archimedeanCopula_comm ψ u v
  rw [hfun, hc]
  rw [hc] at hdc hc0
  exact hasDerivAt_archimedeanCopula_left hcont hanti h1 hv ⟨hu.1, hu.2.le⟩ hlt'
    hdv.hasDerivAt hdc.hasDerivAt hc0

end MathlibExt.Probability
