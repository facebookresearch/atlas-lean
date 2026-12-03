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
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Archimedean construction and its partial derivatives

For any `ψ : ℝ → ℝ`, `archimedeanCopula ψ u v = ψ^{[-1]}(ψ(u) + ψ(v))` for `u, v > 0`, where
`ψ^{[-1]} = generatorPseudoInv ψ` is the pseudo-inverse of `ψ`, which reads `ψ` on `(0, 1]` only.
When `ψ` is a generator in the
sense of Czado and Van Keilegom (2023, Section 3), a continuous, strictly decreasing and convex
function on `[0, 1]` with `ψ(1) = 0`, this is the Archimedean copula of `ψ` there, equation (3.1).

The results below assume only that `ψ` is continuous and strictly decreasing on `(0, 1]` with
`ψ(1) = 0`. Its limit `ψ(0) = lim_{t → 0⁺} ψ(t)` then exists in `(0, ∞]`, and `ψ(u) + ψ(v) < ψ(0)`
is written as `ψ(u) + ψ(v) < ψ(w)` for some `w ∈ (0, 1]`. Under these assumptions alone
`archimedeanCopula ψ` need not be a copula: `MathlibExtTest.Probability.Copula.Archimedean` checks
that it is not one for `ψ(t) = 1 - t²`. On the region `ψ(u) + ψ(v) < ψ(0)` of `(0, 1]²`, with
`C = archimedeanCopula ψ`, one has `ψ(C(u, v)) = ψ(u) + ψ(v)`, and differentiating gives
`∂C/∂u (u, v) = ψ'(u) / ψ'(C(u, v))` and `∂C/∂v (u, v) = ψ'(v) / ψ'(C(u, v))` where these
derivatives exist and `ψ'(C(u, v)) ≠ 0`. Derivatives are taken within `[0, 1]`, so they are
one-sided at `1` and ordinary at points of `(0, 1)`.

## Main definitions

* `generatorPseudoInv ψ s = sup {t ∈ (0, 1] | s ≤ ψ t}`.
* `archimedeanCopula ψ u v = ψ^{[-1]}(ψ u + ψ v)` for `u, v > 0`, and `0` otherwise.

## Main results

* `archimedeanCopula_comm`: `C(u, v) = C(v, u)`.
* `generator_archimedeanCopula`: `ψ(C(u, v)) = ψ(u) + ψ(v)` when `ψ(u) + ψ(v) < ψ(0)`.
* `hasDerivWithinAt_archimedeanCopula`: the two partial derivatives above.

## References

* C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*, Biometrika 110
  (2023), <https://doi.org/10.1093/biomet/asac067>, Section 3, equation (3.1) and the formulas for
  `h_{T|C}` and `h_{C|T}` after it; checked against the open-access preprint arXiv:2104.06872.
-/

@[expose] public section

namespace MathlibExt.Probability

open Set Filter Topology

/-- **Archimedean pseudo-inverse.** For any `ψ : ℝ → ℝ`, read on `(0, 1]`,
`generatorPseudoInv ψ s` is the supremum of `{t ∈ (0, 1] | s ≤ ψ t}`, with the convention that the
supremum of the empty set is `0` (`Real.sSup_empty`).

Source: C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*,
Biometrika 110 (2023), checked against the open-access preprint arXiv:2104.06872: Section 3,
after equation (3.1), defines the pseudo-inverse `ψ^{[-1]}` of a generator `ψ`; the supremum
formula, for any `ψ`, is original to this formalization. -/
noncomputable def generatorPseudoInv (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  sSup {t ∈ Ioc (0 : ℝ) 1 | s ≤ ψ t}

/-- **Archimedean construction from a function ψ.** For any `ψ : ℝ → ℝ`,
`archimedeanCopula ψ u v = ψ^{[-1]}(ψ u + ψ v)`, with `ψ^{[-1]} = generatorPseudoInv ψ`, when
`u > 0` and `v > 0`, and `archimedeanCopula ψ u v = 0` when `u ≤ 0` or `v ≤ 0`.

Source: C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*,
Biometrika 110 (2023), checked against the open-access preprint arXiv:2104.06872: Section 3,
equation (3.1), calls `ψ^{[-1]}(ψ(u) + ψ(v))` the Archimedean copula of `ψ` when `ψ` is a generator
there, a continuous, strictly decreasing and convex function on `[0, 1]` with `ψ(1) = 0`; the
formula for any `ψ` and the value `0` when `u ≤ 0` or `v ≤ 0` are original to this formalization. -/
noncomputable def archimedeanCopula (ψ : ℝ → ℝ) (u v : ℝ) : ℝ :=
  if 0 < u ∧ 0 < v then generatorPseudoInv ψ (ψ u + ψ v) else 0

variable {ψ : ℝ → ℝ}

-- Below `ψ(w)` and above `ψ(1)`, the pseudo-inverse of a continuous, strictly decreasing `ψ`
-- inverts it, with values in `[w, 1]`.
private theorem generatorPseudoInv_spec (hcont : ContinuousOn ψ (Ioc 0 1))
    (hanti : StrictAntiOn ψ (Ioc 0 1)) {w s : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) (hs1 : ψ 1 ≤ s)
    (hsw : s ≤ ψ w) :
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

/-- **Symmetry of the Archimedean construction.** For every `ψ : ℝ → ℝ` and all real `u` and
`v`, `archimedeanCopula ψ u v = archimedeanCopula ψ v u`.

Source: standard; it is immediate from the definition. -/
theorem archimedeanCopula_comm (ψ : ℝ → ℝ) (u v : ℝ) :
    archimedeanCopula ψ u v = archimedeanCopula ψ v u := by
  simp only [archimedeanCopula, and_comm, add_comm]

/-- **`ψ` inverts `archimedeanCopula ψ` below `ψ(0)`.** Let `ψ : ℝ → ℝ` be continuous and strictly
decreasing on `(0, 1]` with `ψ(1) = 0`, and let `ψ(0) = lim_{t → 0⁺} ψ(t)`, finite or `+∞`. Let
`u, v ∈ (0, 1]` satisfy `ψ(u) + ψ(v) < ψ(0)`, that is `ψ(u) + ψ(v) < ψ(w)` for some `w ∈ (0, 1]`.
Then `archimedeanCopula ψ u v = ψ^{[-1]}(ψ(u) + ψ(v))` lies in `(0, 1]` and
`ψ(archimedeanCopula ψ u v) = ψ(u) + ψ(v)`: on this region, `archimedeanCopula ψ u v` is
`ψ^{-1}(ψ(u) + ψ(v))` for the inverse of `ψ` on `(0, 1]`.

Source: C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*,
Biometrika 110 (2023), checked against the open-access preprint arXiv:2104.06872: Section 3, the
definition of the pseudo-inverse of a generator after equation (3.1); the statement for any `ψ`
that is continuous and strictly decreasing on `(0, 1]` is original to this formalization. -/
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

-- The derivative of `g` from that of `f ∘ g = h`, within sets: the within-set form of Mathlib's
-- `HasDerivAt.of_comp_left`, from `HasFDerivWithinAt.of_comp_of_leftInverse`.
private theorem hasDerivWithinAt_of_comp_eq {f g h : ℝ → ℝ} {f' h' a : ℝ} {s t : Set ℝ}
    (hst : Tendsto g (𝓝[s] a) (𝓝[t] (g a))) (hf : HasDerivWithinAt f f' t (g a))
    (hh : HasDerivWithinAt h h' s a) (hf' : f' ≠ 0) (hcomp : f ∘ g =ᶠ[𝓝[s] a] h) (ha : a ∈ s) :
    HasDerivWithinAt g (h' / f') s a := by
  convert (hf.hasFDerivWithinAt.of_comp_of_leftInverse hst hh.hasFDerivWithinAt hcomp
    (f'symm := ContinuousLinearMap.toSpanSingleton ℝ f'⁻¹) (fun _ => by simp [hf'])
    ha).hasDerivWithinAt using 1
  simp [div_eq_mul_inv]

-- Near a point `u > 0`, the intervals `[0, 1]` and `(0, 1]` agree.
private theorem Ioc_mem_nhdsWithin_Icc {u : ℝ} (hu : 0 < u) : Ioc (0 : ℝ) 1 ∈ 𝓝[Icc 0 1] u :=
  mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hu, fun _ hx => ⟨hx.1, hx.2.2⟩⟩

-- The first partial derivative of `archimedeanCopula ψ`, within `[0, 1]`.
private theorem hasDerivWithinAt_archimedeanCopula_left (hcont : ContinuousOn ψ (Ioc 0 1))
    (hanti : StrictAntiOn ψ (Ioc 0 1)) (h1 : ψ 1 = 0) {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (hv : v ∈ Ioc (0 : ℝ) 1) (hlt : ∃ w ∈ Ioc (0 : ℝ) 1, ψ u + ψ v < ψ w) {ψu ψc : ℝ}
    (hψu : HasDerivWithinAt ψ ψu (Icc 0 1) u)
    (hψc : HasDerivWithinAt ψ ψc (Icc 0 1) (archimedeanCopula ψ u v)) (hψc0 : ψc ≠ 0) :
    HasDerivWithinAt (fun u' => archimedeanCopula ψ u' v) (ψu / ψc) (Icc 0 1) u := by
  obtain ⟨w, hw, hltw⟩ := hlt
  have hIoc : Ioc (0 : ℝ) 1 ∈ 𝓝[Icc 0 1] u := Ioc_mem_nhdsWithin_Icc hu.1
  -- `u' ↦ ψ u' + ψ v` is continuous within `[0, 1]` at `u`.
  have hψcont : ContinuousWithinAt (fun u' => ψ u' + ψ v) (Icc 0 1) u :=
    ((hcont u hu).mono_of_mem_nhdsWithin hIoc).add continuousWithinAt_const
  have hev : ∀ᶠ u' in 𝓝[Icc 0 1] u, u' ∈ Ioc (0 : ℝ) 1 ∧ ψ u' + ψ v < ψ w := by
    filter_upwards [hIoc, hψcont.tendsto.eventually (Iio_mem_nhds hltw)] with u' h₁ h₂
    exact ⟨h₁, h₂⟩
  have hgen : ∀ᶠ u' in 𝓝[Icc 0 1] u, archimedeanCopula ψ u' v ∈ Ioc (0 : ℝ) 1 ∧
      ψ (archimedeanCopula ψ u' v) = ψ u' + ψ v := by
    filter_upwards [hev] with u' hu'
    exact generator_archimedeanCopula hcont hanti h1 hu'.1 hv ⟨w, hw, hu'.2⟩
  obtain ⟨hc, hψc'⟩ := generator_archimedeanCopula hcont hanti h1 hu hv ⟨w, hw, hltw⟩
  -- `u' ↦ archimedeanCopula ψ u' v` is continuous within `[0, 1]` at `u`, into `[0, 1]`.
  have hst : Tendsto (fun u' => archimedeanCopula ψ u' v) (𝓝[Icc 0 1] u)
      (𝓝[Icc 0 1] (archimedeanCopula ψ u v)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩, ?_⟩
    · rcases le_or_gt a 0 with ha0 | ha0
      · filter_upwards [hgen] with u' hu' using ha0.trans_lt hu'.1.1
      · have ha' : a ∈ Ioc (0 : ℝ) 1 := ⟨ha0, ha.le.trans hc.2⟩
        have hψa : ψ u + ψ v < ψ a := lt_of_eq_of_lt hψc'.symm (hanti ha' hc ha)
        filter_upwards [hgen, hψcont.tendsto.eventually (Iio_mem_nhds hψa)] with u' hu' hu''
        by_contra hle
        exact absurd (hanti.antitoneOn hu'.1 ha' (not_lt.1 hle))
          (not_le.2 (lt_of_eq_of_lt hu'.2 hu''))
    · rcases lt_or_ge 1 b with hb1 | hb1
      · filter_upwards [hgen] with u' hu' using hu'.1.2.trans_lt hb1
      · have hb' : b ∈ Ioc (0 : ℝ) 1 := ⟨hc.1.trans hb, hb1⟩
        have hψb : ψ b < ψ u + ψ v := lt_of_lt_of_eq (hanti hc hb' hb) hψc'
        filter_upwards [hgen, hψcont.tendsto.eventually (Ioi_mem_nhds hψb)] with u' hu' hu''
        by_contra hle
        exact absurd (hanti.antitoneOn hb' hu'.1 (not_lt.1 hle))
          (not_le.2 (lt_of_lt_of_eq hu'' hu'.2.symm))
    · filter_upwards [hgen] with u' hu' using ⟨hu'.1.1.le, hu'.1.2⟩
  have hcomp : ψ ∘ (fun u' => archimedeanCopula ψ u' v) =ᶠ[𝓝[Icc 0 1] u]
      fun u' => ψ u' + ψ v := by
    filter_upwards [hgen] with u' hu' using hu'.2
  exact hasDerivWithinAt_of_comp_eq hst hψc (hψu.add_const (ψ v)) hψc0 hcomp ⟨hu.1.le, hu.2⟩

/-- **Partial derivatives of `archimedeanCopula ψ`.** Let `ψ : ℝ → ℝ` be continuous and strictly
decreasing on `(0, 1]` with `ψ(1) = 0`, let `ψ(0) = lim_{t → 0⁺} ψ(t)`, finite or `+∞`, and write
`C = archimedeanCopula ψ`. Let `u, v ∈ (0, 1]` satisfy `ψ(u) + ψ(v) < ψ(0)`, that is
`ψ(u) + ψ(v) < ψ(w)` for some `w ∈ (0, 1]`. Derivatives are taken within `[0, 1]`: one-sided at the
point `1`, ordinary at points of `(0, 1)`. If `ψ` is differentiable within `[0, 1]` at `u` and at
`C(u, v)`, with derivative `ψ'(C(u, v)) ≠ 0` there, then `u' ↦ C(u', v)` has derivative
`ψ'(u) / ψ'(C(u, v))` at `u`, within `[0, 1]`; symmetrically, if `ψ` is differentiable within
`[0, 1]` at `v` and at `C(u, v)`, with `ψ'(C(u, v)) ≠ 0`, then `v' ↦ C(u, v')` has derivative
`ψ'(v) / ψ'(C(u, v))` at `v`, within `[0, 1]`. No convexity of `ψ` is assumed. Czado and
Van Keilegom write these partial derivatives `h_{C|T}(v | u) = ∂C/∂u (u, v)` and
`h_{T|C}(u | v) = ∂C/∂v (u, v)`, and call them conditional distribution functions.

Source: C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*,
Biometrika 110 (2023), checked against the open-access preprint arXiv:2104.06872: Section 3, the
formulas for `h_{T|C}` and `h_{C|T}` after equation (3.1), for a generator `ψ` and `0 < u, v < 1`,
provided the derivatives and inverses in them exist; the edges `u = 1` and `v = 1` and the
explicit conditions under which the derivatives exist are original to this formalization. -/
theorem hasDerivWithinAt_archimedeanCopula (hcont : ContinuousOn ψ (Ioc 0 1))
    (hanti : StrictAntiOn ψ (Ioc 0 1)) (h1 : ψ 1 = 0) {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (hv : v ∈ Ioc (0 : ℝ) 1) (hlt : ∃ w ∈ Ioc (0 : ℝ) 1, ψ u + ψ v < ψ w) :
    (DifferentiableWithinAt ℝ ψ (Icc 0 1) u →
        DifferentiableWithinAt ℝ ψ (Icc 0 1) (archimedeanCopula ψ u v) →
        derivWithin ψ (Icc 0 1) (archimedeanCopula ψ u v) ≠ 0 →
        HasDerivWithinAt (fun u' => archimedeanCopula ψ u' v)
          (derivWithin ψ (Icc 0 1) u / derivWithin ψ (Icc 0 1) (archimedeanCopula ψ u v))
          (Icc 0 1) u) ∧
      (DifferentiableWithinAt ℝ ψ (Icc 0 1) v →
        DifferentiableWithinAt ℝ ψ (Icc 0 1) (archimedeanCopula ψ u v) →
        derivWithin ψ (Icc 0 1) (archimedeanCopula ψ u v) ≠ 0 →
        HasDerivWithinAt (fun v' => archimedeanCopula ψ u v')
          (derivWithin ψ (Icc 0 1) v / derivWithin ψ (Icc 0 1) (archimedeanCopula ψ u v))
          (Icc 0 1) v) := by
  refine ⟨fun hdu hdc hc0 => hasDerivWithinAt_archimedeanCopula_left hcont hanti h1 hu hv hlt
    hdu.hasDerivWithinAt hdc.hasDerivWithinAt hc0, fun hdv hdc hc0 => ?_⟩
  have hlt' : ∃ w ∈ Ioc (0 : ℝ) 1, ψ v + ψ u < ψ w := by
    obtain ⟨w, hw, h⟩ := hlt
    exact ⟨w, hw, by linarith⟩
  have hfun : (fun v' => archimedeanCopula ψ u v') = fun v' => archimedeanCopula ψ v' u := by
    funext v'
    exact archimedeanCopula_comm ψ u v'
  have hc : archimedeanCopula ψ u v = archimedeanCopula ψ v u := archimedeanCopula_comm ψ u v
  rw [hfun, hc]
  rw [hc] at hdc hc0
  exact hasDerivWithinAt_archimedeanCopula_left hcont hanti h1 hv hu hlt'
    hdv.hasDerivWithinAt hdc.hasDerivWithinAt hc0

end MathlibExt.Probability
