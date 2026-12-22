/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

@[expose] public section

/-!
# A tariff with rebated revenue shifts variety toward high quality

In the Fajgelbaum–Grossman–Helpman two-country model with costless trade, all high-quality
varieties made in `R` and all low-quality varieties made in `P`, country `R` levies a specific
tariff `T > 0` on imports and rebates the revenue as an equal lump sum `r`. This module proves:

* `Model.Assumptions.rebate_mem_Ioo` (Part 1): every solution `r` of the balanced-budget
  condition (R) satisfies `0 < r < T`;
* `Model.Assumptions.taxedShareL_lt_shareL` (Part 2): at given numbers of varieties the taxed
  low-quality share in `R` is strictly below the untaxed share at every income;
* `Model.Assumptions.resource_identity` and `Model.Assumptions.lt_of_isTariffEq` (Part 3): every
  tariff equilibrium satisfies `n_L x_L + n_H x_H = N^R + N^P`, `n_H > n̄_H` and `n_L < n̄_L`.

As on the pinned page, transport is costless (`λ_L = λ_H = 1`) and the specialization pattern
(all high quality in `R`, all low quality in `P`) is imposed; the source instead places the tariff
in a setting with transport costs "positive but close to zero". The model is stated for arbitrary
positive continuous income effects `φ_q` and probability income distributions, as a
generalization of the displayed share equations with the tariff and rebate factors specified; it
does not claim that arbitrary income effects satisfy the source's demand derivation.
`Model.ofPrimitives` builds the source's case `φ_q(y) = e^{(y − c_q) q − θ_q}`,
`x_q = f_q q / θ_q`, and `Model.assumptions_ofPrimitives` checks the assumptions there.

The comparison in Part 3 is relative to the integrated equilibrium; that it exists and is unique
(the autarky uniqueness result for the world economy) is taken as hypotheses of
`lt_of_isTariffEq`. Existence or uniqueness of a solution of (R) or of a tariff equilibrium is not
claimed, no no-entry or location result is stated, and the welfare results are not stated.

## References

* P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and
  international trade", Journal of Political Economy 119 (2011), 721–765, Section VI, p. 748 and
  fn. 30, and p. 749 (market clearing and (19)); Section V.A, pp. 744–745 (the integrated
  equilibrium) and Section V.B, p. 747 ((19)). Read in the typeset journal version.
-/

open MeasureTheory Real Set Filter
open scoped Topology

namespace Domains.Economics.Trade.TariffRebate

/-- The primitives of the two-country, two-quality model with costless trade, each quality made
in one country: qualities `0 < L < H`, parameters `θ_L, θ_H`, break-even sales `x_L, x_H`,
populations `N^R, N^P`, income effects `φ_L, φ_H` and income distributions `G^R, G^P`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and
international trade", Journal of Political Economy 119 (2011), 721–765, Section V.B, p. 747. -/
structure Model where
  /-- The low quality. -/
  L : ℝ
  /-- The high quality. -/
  H : ℝ
  /-- The nesting parameter of quality `L`. -/
  θL : ℝ
  /-- The nesting parameter of quality `H`. -/
  θH : ℝ
  /-- Break-even sales of a variety of quality `L`. -/
  xL : ℝ
  /-- Break-even sales of a variety of quality `H`. -/
  xH : ℝ
  /-- The population of `R`. -/
  NR : ℝ
  /-- The population of `P`. -/
  NP : ℝ
  /-- The income effect on demand for quality `L`. -/
  φL : ℝ → ℝ
  /-- The income effect on demand for quality `H`. -/
  φH : ℝ → ℝ
  /-- The income distribution of `R`. -/
  GR : Measure ℝ
  /-- The income distribution of `P`. -/
  GP : Measure ℝ

/-- The standing assumptions: `0 < L < H`, `θ_q ∈ (0, 1)`, `x_q, N^k > 0`, positive continuous
income effects and probability income distributions.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, Journal of Political Economy 119 (2011),
Sections II–III and V. -/
structure Model.Assumptions (M : Model) : Prop where
  L_pos : 0 < M.L
  L_lt_H : M.L < M.H
  θL_mem : M.θL ∈ Ioo (0 : ℝ) 1
  θH_mem : M.θH ∈ Ioo (0 : ℝ) 1
  xL_pos : 0 < M.xL
  xH_pos : 0 < M.xH
  NR_pos : 0 < M.NR
  NP_pos : 0 < M.NP
  φL_pos : ∀ y, 0 < M.φL y
  φH_pos : ∀ y, 0 < M.φH y
  φL_cont : Continuous M.φL
  φH_cont : Continuous M.φH
  probR : IsProbabilityMeasure M.GR
  probP : IsProbabilityMeasure M.GP

/-- The income effect `φ_q(y) = e^{(y − c_q) q − θ_q}`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, Journal of Political Economy 119 (2011),
Section II.B (demand (7)). -/
noncomputable def incomeEffect (c q θ y : ℝ) : ℝ := exp ((y - c) * q - θ)

/-- The model built from the source's primitives: `φ_q(y) = e^{(y − c_q) q − θ_q}` and
`x_q = f_q q / θ_q`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, Journal of Political Economy 119 (2011),
Section II.B and Section III (break-even sales (9)). -/
noncomputable def Model.ofPrimitives (L H cL cH θL θH fL fH NR NP : ℝ) (GR GP : Measure ℝ) :
    Model where
  L := L
  H := H
  θL := θL
  θH := θH
  xL := fL * L / θL
  xH := fH * H / θH
  NR := NR
  NP := NP
  φL := incomeEffect cL L θL
  φH := incomeEffect cH H θH
  GR := GR
  GP := GP

/-- The source's primitives satisfy the standing assumptions.

Derived here. -/
theorem Model.assumptions_ofPrimitives {L H cL cH θL θH fL fH NR NP : ℝ} {GR GP : Measure ℝ}
    (hL : 0 < L) (hLH : L < H) (hθL : θL ∈ Ioo (0 : ℝ) 1) (hθH : θH ∈ Ioo (0 : ℝ) 1)
    (hfL : 0 < fL) (hfH : 0 < fH) (hNR : 0 < NR) (hNP : 0 < NP) [IsProbabilityMeasure GR]
    [IsProbabilityMeasure GP] :
    (Model.ofPrimitives L H cL cH θL θH fL fH NR NP GR GP).Assumptions where
  L_pos := hL
  L_lt_H := hLH
  θL_mem := hθL
  θH_mem := hθH
  xL_pos := div_pos (mul_pos hfL hL) hθL.1
  xH_pos := div_pos (mul_pos hfH (hL.trans hLH)) hθH.1
  NR_pos := hNR
  NP_pos := hNP
  φL_pos := fun _ => exp_pos _
  φH_pos := fun _ => exp_pos _
  φL_cont := by unfold Model.ofPrimitives incomeEffect; fun_prop
  φH_cont := by unfold Model.ofPrimitives incomeEffect; fun_prop
  probR := (inferInstance : IsProbabilityMeasure GR)
  probP := (inferInstance : IsProbabilityMeasure GP)

namespace Model

variable (M : Model)

/-- The nested-logit denominator `n_L^{θ_L} φ_L(y) + n_H^{θ_H} φ_H(y)`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, Journal of Political Economy 119 (2011),
Section II.B (demand (7)). -/
noncomputable def den (nL nH y : ℝ) : ℝ := nL ^ M.θL * M.φL y + nH ^ M.θH * M.φH y

/-- The untaxed share `ρ_L(y)` of residents with income `y` who buy quality `L`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, Journal of Political Economy 119 (2011),
Section II.B (demand (7)). -/
noncomputable def shareL (nL nH y : ℝ) : ℝ := nL ^ M.θL * M.φL y / M.den nL nH y

/-- The untaxed share `ρ_H(y)` of residents with income `y` who buy quality `H`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, Journal of Political Economy 119 (2011),
Section II.B (demand (7)). -/
noncomputable def shareH (nL nH y : ℝ) : ℝ := nH ^ M.θH * M.φH y / M.den nL nH y

/-- The share `ρ^R_L(y; r)` in `R` under the specific tariff `T` on imports with rebate `r`:
`n_L^{θ_L} φ_L(y) e^{(r − T)L} / (n_L^{θ_L} φ_L(y) e^{(r − T)L} + n_H^{θ_H} φ_H(y) e^{rH})`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, Journal of Political Economy 119 (2011),
Section VI, p. 748 (the tariff-ridden demands `d^R_L`, `d^R_H`). -/
noncomputable def taxedShareL (T r nL nH y : ℝ) : ℝ :=
  nL ^ M.θL * M.φL y * exp ((r - T) * M.L) /
    (nL ^ M.θL * M.φL y * exp ((r - T) * M.L) + nH ^ M.θH * M.φH y * exp (r * M.H))

/-- The share `ρ^R_H = 1 − ρ^R_L` in `R` under the tariff with rebate.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, Journal of Political Economy 119 (2011),
Section VI, p. 748. -/
noncomputable def taxedShareH (T r nL nH y : ℝ) : ℝ := 1 - M.taxedShareL T r nL nH y

/-- The balanced-budget rebate condition (R): `r = T 𝔼^R[ρ^R_L(y; r)]`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, Journal of Political Economy 119 (2011),
Section VI, p. 748 and fn. 30 (`r = t n_L d^R_L / N^R`). -/
def RebateEq (T r nL nH : ℝ) : Prop := r = T * ∫ y, M.taxedShareL T r nL nH y ∂M.GR

/-- A tariff equilibrium: `n_L, n_H > 0`, the rebate condition (R) and the two break-even
conditions.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, Journal of Political Economy 119 (2011),
Section VI, pp. 748–749 (market clearing). -/
def IsTariffEq (T nL nH r : ℝ) : Prop :=
  0 < nL ∧ 0 < nH ∧ M.RebateEq T r nL nH ∧
    M.NP * ∫ y, M.shareL nL nH y ∂M.GP + M.NR * ∫ y, M.taxedShareL T r nL nH y ∂M.GR =
      nL * M.xL ∧
    M.NR * ∫ y, M.taxedShareH T r nL nH y ∂M.GR + M.NP * ∫ y, M.shareH nL nH y ∂M.GP =
      nH * M.xH

/-- The integrated equilibrium conditions: `(n_L, n_H)` with `n_L, n_H > 0` solving the autarky
market-clearing conditions `x_q = N^W 𝔼^W[n_q^{θ_q − 1} φ_q / (n_L^{θ_L} φ_L + n_H^{θ_H} φ_H)]`
for the world population `N^W = N^R + N^P` and income distribution
`G^W = (N^R G^R + N^P G^P)/N^W`, so `N^W 𝔼^W = N^R 𝔼^R + N^P 𝔼^P`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, Journal of Political Economy 119 (2011),
Section V.A, pp. 744–745, and Section III (market clearing (11)). -/
def IsIntegratedEq (nL nH : ℝ) : Prop :=
  0 < nL ∧ 0 < nH ∧
    M.xL = M.NR * ∫ y, nL ^ (M.θL - 1) * M.φL y / M.den nL nH y ∂M.GR +
      M.NP * ∫ y, nL ^ (M.θL - 1) * M.φL y / M.den nL nH y ∂M.GP ∧
    M.xH = M.NR * ∫ y, nH ^ (M.θH - 1) * M.φH y / M.den nL nH y ∂M.GR +
      M.NP * ∫ y, nH ^ (M.θH - 1) * M.φH y / M.den nL nH y ∂M.GP

/-- The resource line `n_L = (N^R + N^P − t x_H) / x_L` as a function of `n_H = t`.

Derived here. -/
noncomputable def lineL (t : ℝ) : ℝ := (M.NR + M.NP - t * M.xH) / M.xL

/-- The untaxed excess world demand for high-quality varieties along the resource line,
`N^R 𝔼^R[ρ_H] + N^P 𝔼^P[ρ_H] − t x_H` at `(n_L, n_H) = (lineL t, t)`.

Derived here. -/
noncomputable def excessH (t : ℝ) : ℝ :=
  M.NR * ∫ y, M.shareH (M.lineL t) t y ∂M.GR + M.NP * ∫ y, M.shareH (M.lineL t) t y ∂M.GP -
    t * M.xH

variable {M}

/-- A bounded continuous function is integrable for a finite measure.

Derived here. -/
theorem integrable_of_bdd {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hb : ∀ y, |f y| ≤ C) : Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)

/-- A positive bounded continuous function has positive integral for a probability measure.

Derived here. -/
theorem integral_pos_of_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Continuous f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) (hpos : ∀ y, 0 < f y) :
    0 < ∫ y, f y ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun y => (hpos y).le) (integrable_of_bdd hf hb)]
  have : Function.support f = univ := by ext y; simp [(hpos y).ne']
  rw [this, measure_univ]; exact one_pos

/-- A continuous function with values in `(0, 1)` has integral in `(0, 1)` for a probability
measure.

Derived here. -/
theorem integral_mem_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : ∀ y, 0 < f y) (h1 : ∀ y, f y < 1) :
    ∫ y, f y ∂μ ∈ Ioo (0 : ℝ) 1 := by
  have hb : ∀ y, |f y| ≤ 1 := fun y => by rw [abs_of_pos (h0 y)]; exact (h1 y).le
  refine ⟨integral_pos_of_pos hf hb h0, ?_⟩
  have h := integral_pos_of_pos (μ := μ) (f := fun y => 1 - f y) (continuous_const.sub hf)
    (C := 1) (fun y => by rw [abs_of_pos (by linarith [h1 y])]; linarith [h0 y])
    (fun y => by linarith [h1 y])
  rw [integral_sub (integrable_const 1) (integrable_of_bdd hf hb)] at h
  simp at h
  linarith

/-- Strict pointwise order of bounded continuous functions gives strict order of integrals for a
probability measure.

Derived here. -/
theorem integral_lt_integral_of_lt {μ : Measure ℝ} [IsProbabilityMeasure μ] {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {C : ℝ} (hfb : ∀ y, |f y| ≤ C) (hgb : ∀ y, |g y| ≤ C)
    (hlt : ∀ y, f y < g y) : ∫ y, f y ∂μ < ∫ y, g y ∂μ := by
  have h := integral_pos_of_pos (μ := μ) (f := fun y => g y - f y) (hg.sub hf) (C := C + C)
    (fun y => (abs_sub _ _).trans (add_le_add (hgb y) (hfb y))) (fun y => by linarith [hlt y])
  rw [integral_sub (integrable_of_bdd hg hgb) (integrable_of_bdd hf hfb)] at h
  linarith

/-- The comparison `a u / (a u + b v) < a / (a + b)` for `a, b, u > 0` and `u < v`.

Derived here. -/
theorem frac_lt {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (huv : u < v) :
    a * u / (a * u + b * v) < a / (a + b) := by
  have hv : 0 < v := hu.trans huv
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (mul_pos ha hb) (sub_pos.mpr huv)]

namespace Assumptions

variable (hA : M.Assumptions)
include hA

/-- The nested-logit denominator is positive.

Derived here. -/
theorem den_pos {nL nH : ℝ} (hL : 0 < nL) (hH : 0 < nH) (y : ℝ) : 0 < M.den nL nH y :=
  add_pos (mul_pos (rpow_pos_of_pos hL _) (hA.φL_pos y))
    (mul_pos (rpow_pos_of_pos hH _) (hA.φH_pos y))

/-- The untaxed shares sum to one.

Derived here. -/
theorem shareL_add_shareH {nL nH : ℝ} (hL : 0 < nL) (hH : 0 < nH) (y : ℝ) :
    M.shareL nL nH y + M.shareH nL nH y = 1 := by
  unfold shareL shareH
  rw [← add_div, div_eq_one_iff_eq (hA.den_pos hL hH y).ne']
  rfl

/-- The untaxed low-quality share lies in `(0, 1)`.

Derived here. -/
theorem shareL_mem_Ioo {nL nH : ℝ} (hL : 0 < nL) (hH : 0 < nH) (y : ℝ) :
    M.shareL nL nH y ∈ Ioo (0 : ℝ) 1 := by
  have ha := mul_pos (rpow_pos_of_pos hL M.θL) (hA.φL_pos y)
  have hb := mul_pos (rpow_pos_of_pos hH M.θH) (hA.φH_pos y)
  unfold shareL den
  exact ⟨div_pos ha (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr (by linarith)⟩

/-- The untaxed high-quality share lies in `(0, 1)`.

Derived here. -/
theorem shareH_mem_Ioo {nL nH : ℝ} (hL : 0 < nL) (hH : 0 < nH) (y : ℝ) :
    M.shareH nL nH y ∈ Ioo (0 : ℝ) 1 := by
  have h := hA.shareL_add_shareH hL hH y
  have := hA.shareL_mem_Ioo hL hH y
  exact ⟨by linarith [this.2], by linarith [this.1]⟩

/-- The untaxed low-quality share is continuous in income.

Derived here. -/
theorem continuous_shareL {nL nH : ℝ} (hL : 0 < nL) (hH : 0 < nH) :
    Continuous (M.shareL nL nH) :=
  (continuous_const.mul hA.φL_cont).div
    ((continuous_const.mul hA.φL_cont).add (continuous_const.mul hA.φH_cont))
    fun y => (hA.den_pos hL hH y).ne'

/-- The untaxed high-quality share is continuous in income.

Derived here. -/
theorem continuous_shareH {nL nH : ℝ} (hL : 0 < nL) (hH : 0 < nH) :
    Continuous (M.shareH nL nH) :=
  (continuous_const.mul hA.φH_cont).div
    ((continuous_const.mul hA.φL_cont).add (continuous_const.mul hA.φH_cont))
    fun y => (hA.den_pos hL hH y).ne'

/-- The taxed low-quality share lies in `(0, 1)`.

Derived here. -/
theorem taxedShareL_mem_Ioo (T r : ℝ) {nL nH : ℝ} (hL : 0 < nL) (hH : 0 < nH) (y : ℝ) :
    M.taxedShareL T r nL nH y ∈ Ioo (0 : ℝ) 1 := by
  have ha := mul_pos (mul_pos (rpow_pos_of_pos hL M.θL) (hA.φL_pos y)) (exp_pos ((r - T) * M.L))
  have hb := mul_pos (mul_pos (rpow_pos_of_pos hH M.θH) (hA.φH_pos y)) (exp_pos (r * M.H))
  unfold taxedShareL
  exact ⟨div_pos ha (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr (by linarith)⟩

/-- The taxed low-quality share is continuous in income.

Derived here. -/
theorem continuous_taxedShareL (T r : ℝ) {nL nH : ℝ} (hL : 0 < nL) (hH : 0 < nH) :
    Continuous (M.taxedShareL T r nL nH) := by
  refine ((continuous_const.mul hA.φL_cont).mul continuous_const).div
    (((continuous_const.mul hA.φL_cont).mul continuous_const).add
      ((continuous_const.mul hA.φH_cont).mul continuous_const)) fun y => ?_
  have ha := mul_pos (mul_pos (rpow_pos_of_pos hL M.θL) (hA.φL_pos y)) (exp_pos ((r - T) * M.L))
  have hb := mul_pos (mul_pos (rpow_pos_of_pos hH M.θH) (hA.φH_pos y)) (exp_pos (r * M.H))
  exact (add_pos ha hb).ne'

/-- **The rebate lies strictly between zero and the tariff (Part 1).** For `n_L, n_H > 0` and
`T > 0`, every solution `r` of (R) satisfies `0 < r < T`.

Derived here: `ρ^R_L(y; r) ∈ (0, 1)` for every income, so its expectation does too.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and
international trade", Journal of Political Economy 119 (2011), 721–765, Section VI, p. 748 and
fn. 30 ("r = tr^R_L > 0", "r − t = −t(1 − r^R_L) < 0"). -/
theorem rebate_mem_Ioo {T r nL nH : ℝ} (hT : 0 < T) (hL : 0 < nL) (hH : 0 < nH)
    (hr : M.RebateEq T r nL nH) : r ∈ Ioo (0 : ℝ) T := by
  have := hA.probR
  have hI := integral_mem_Ioo (μ := M.GR) (hA.continuous_taxedShareL T r hL hH)
    (fun y => (hA.taxedShareL_mem_Ioo T r hL hH y).1)
    (fun y => (hA.taxedShareL_mem_Ioo T r hL hH y).2)
  rw [hr]
  exact ⟨mul_pos hT hI.1, by nlinarith [hI.2]⟩

/-- **The tariff with rebate shifts demand in `R` toward high quality (Part 2).** At given
`n_L, n_H > 0`, `T > 0` and any solution `r` of (R), `ρ^R_L(y; r)` is strictly smaller than the
untaxed share at every income `y`.

Derived here: by Part 1, `e^{(r − T)L} < 1 < e^{rH}`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and
international trade", Journal of Political Economy 119 (2011), 721–765, Section VI, p. 748 and
fn. 30 ("the tariff-cum-redistribution shifts demand in R from low-quality goods to
high-quality goods, for given numbers of each type of product"). -/
theorem taxedShareL_lt_shareL {T r nL nH : ℝ} (hT : 0 < T) (hL : 0 < nL) (hH : 0 < nH)
    (hr : M.RebateEq T r nL nH) (y : ℝ) : M.taxedShareL T r nL nH y < M.shareL nL nH y := by
  have hrT := hA.rebate_mem_Ioo hT hL hH hr
  have hHq : 0 < M.H := hA.L_pos.trans hA.L_lt_H
  have hexp : exp ((r - T) * M.L) < exp (r * M.H) :=
    exp_lt_exp.mpr (by nlinarith [hrT.1, hrT.2, hA.L_pos, hHq])
  have h := frac_lt (mul_pos (rpow_pos_of_pos hL M.θL) (hA.φL_pos y))
    (mul_pos (rpow_pos_of_pos hH M.θH) (hA.φH_pos y)) (exp_pos _) hexp
  unfold taxedShareL shareL den
  convert h using 1

/-- **The resource constraint (Part 3).** Every tariff equilibrium has
`n_L x_L + n_H x_H = N^R + N^P`.

Derived here: adding the two break-even conditions, as `ρ_L + ρ_H = 1` in both countries.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, Journal of Political Economy 119 (2011),
Section V.B, p. 747 ((19)) and Section VI, p. 749. -/
theorem resource_identity {T nL nH r : ℝ} (heq : M.IsTariffEq T nL nH r) :
    nL * M.xL + nH * M.xH = M.NR + M.NP := by
  obtain ⟨hL, hH, -, h1, h2⟩ := heq
  have := hA.probR
  have := hA.probP
  have bL : ∀ y, |M.shareL nL nH y| ≤ 1 := fun y => by
    rw [abs_of_pos (hA.shareL_mem_Ioo hL hH y).1]; exact (hA.shareL_mem_Ioo hL hH y).2.le
  have bH : ∀ y, |M.shareH nL nH y| ≤ 1 := fun y => by
    rw [abs_of_pos (hA.shareH_mem_Ioo hL hH y).1]; exact (hA.shareH_mem_Ioo hL hH y).2.le
  have bT : ∀ y, |M.taxedShareL T r nL nH y| ≤ 1 := fun y => by
    rw [abs_of_pos (hA.taxedShareL_mem_Ioo T r hL hH y).1]
    exact (hA.taxedShareL_mem_Ioo T r hL hH y).2.le
  have hP : ∫ y, M.shareL nL nH y ∂M.GP + ∫ y, M.shareH nL nH y ∂M.GP = 1 := by
    rw [← integral_add (integrable_of_bdd (hA.continuous_shareL hL hH) bL)
      (integrable_of_bdd (hA.continuous_shareH hL hH) bH)]
    simp [hA.shareL_add_shareH hL hH]
  have hR : ∫ y, M.taxedShareH T r nL nH y ∂M.GR = 1 - ∫ y, M.taxedShareL T r nL nH y ∂M.GR := by
    unfold taxedShareH
    rw [integral_sub (integrable_const 1)
      (integrable_of_bdd (hA.continuous_taxedShareL T r hL hH) bT)]
    simp
  rw [hR] at h2
  linear_combination -h1 - h2 + M.NP * hP

/-- The expected untaxed shares sum to one.

Derived here. -/
theorem integral_shareL_add_shareH {μ : Measure ℝ} [IsProbabilityMeasure μ] {nL nH : ℝ}
    (hL : 0 < nL) (hH : 0 < nH) :
    ∫ y, M.shareL nL nH y ∂μ + ∫ y, M.shareH nL nH y ∂μ = 1 := by
  have bL : ∀ y, |M.shareL nL nH y| ≤ 1 := fun y => by
    rw [abs_of_pos (hA.shareL_mem_Ioo hL hH y).1]; exact (hA.shareL_mem_Ioo hL hH y).2.le
  have bH : ∀ y, |M.shareH nL nH y| ≤ 1 := fun y => by
    rw [abs_of_pos (hA.shareH_mem_Ioo hL hH y).1]; exact (hA.shareH_mem_Ioo hL hH y).2.le
  rw [← integral_add (integrable_of_bdd (hA.continuous_shareL hL hH) bL)
    (integrable_of_bdd (hA.continuous_shareH hL hH) bH)]
  simp [hA.shareL_add_shareH hL hH]

omit hA in
/-- The integrated equilibrium conditions in share form:
`n_q x_q = N^R 𝔼^R[ρ_q] + N^P 𝔼^P[ρ_q]`.

Derived here, multiplying the market-clearing condition by `n_q > 0`. -/
theorem isIntegratedEq_iff {nL nH : ℝ} :
    M.IsIntegratedEq nL nH ↔ 0 < nL ∧ 0 < nH ∧
      nL * M.xL = M.NR * ∫ y, M.shareL nL nH y ∂M.GR + M.NP * ∫ y, M.shareL nL nH y ∂M.GP ∧
      nH * M.xH = M.NR * ∫ y, M.shareH nL nH y ∂M.GR + M.NP * ∫ y, M.shareH nL nH y ∂M.GP := by
  constructor
  · rintro ⟨hL, hH, h1, h2⟩
    refine ⟨hL, hH, ?_, ?_⟩
    · have e : ∀ μ : Measure ℝ, ∫ y, M.shareL nL nH y ∂μ =
          nL * ∫ y, nL ^ (M.θL - 1) * M.φL y / M.den nL nH y ∂μ := fun μ => by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [shareL, Real.rpow_sub_one hL.ne']
        field_simp
      rw [e, e, h1]; ring
    · have e : ∀ μ : Measure ℝ, ∫ y, M.shareH nL nH y ∂μ =
          nH * ∫ y, nH ^ (M.θH - 1) * M.φH y / M.den nL nH y ∂μ := fun μ => by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [shareH, Real.rpow_sub_one hH.ne']
        field_simp
      rw [e, e, h2]; ring
  · rintro ⟨hL, hH, h1, h2⟩
    refine ⟨hL, hH, ?_, ?_⟩
    · have e : ∀ μ : Measure ℝ, ∫ y, M.shareL nL nH y ∂μ =
          nL * ∫ y, nL ^ (M.θL - 1) * M.φL y / M.den nL nH y ∂μ := fun μ => by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [shareL, Real.rpow_sub_one hL.ne']
        field_simp
      rw [e, e] at h1
      have : nL * (M.xL - (M.NR * ∫ y, nL ^ (M.θL - 1) * M.φL y / M.den nL nH y ∂M.GR +
          M.NP * ∫ y, nL ^ (M.θL - 1) * M.φL y / M.den nL nH y ∂M.GP)) = 0 := by
        linear_combination h1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hL.ne'
      · linarith
    · have e : ∀ μ : Measure ℝ, ∫ y, M.shareH nL nH y ∂μ =
          nH * ∫ y, nH ^ (M.θH - 1) * M.φH y / M.den nL nH y ∂μ := fun μ => by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [shareH, Real.rpow_sub_one hH.ne']
        field_simp
      rw [e, e] at h2
      have : nH * (M.xH - (M.NR * ∫ y, nH ^ (M.θH - 1) * M.φH y / M.den nL nH y ∂M.GR +
          M.NP * ∫ y, nH ^ (M.θH - 1) * M.φH y / M.den nL nH y ∂M.GP)) = 0 := by
        linear_combination h2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hH.ne'
      · linarith

/-- The resource line has `n_L > 0` for `n_H < (N^R + N^P)/x_H`.

Derived here. -/
theorem lineL_pos {t : ℝ} (ht : t < (M.NR + M.NP) / M.xH) : 0 < M.lineL t := by
  unfold lineL
  apply div_pos _ hA.xL_pos
  rw [lt_div_iff₀ hA.xH_pos] at ht
  linarith

/-- The excess demand is continuous on the open resource line.

Derived here, by dominated convergence with bound `1`. -/
theorem continuousOn_excessH :
    ContinuousOn M.excessH (Ioo 0 ((M.NR + M.NP) / M.xH)) := by
  have := hA.probR
  have := hA.probP
  have hθL := hA.θL_mem
  have hθH := hA.θH_mem
  have key : ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
      ContinuousOn (fun t => ∫ y, M.shareH (M.lineL t) t y ∂μ)
        (Ioo 0 ((M.NR + M.NP) / M.xH)) := by
    intro μ _
    refine continuousOn_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro t ht
      exact (hA.continuous_shareH (hA.lineL_pos ht.2) ht.1).aestronglyMeasurable
    · intro t ht
      refine Eventually.of_forall fun y => ?_
      have h := hA.shareH_mem_Ioo (hA.lineL_pos ht.2) ht.1 y
      rw [Real.norm_eq_abs, abs_of_pos h.1]; exact h.2.le
    · refine Eventually.of_forall fun y => ?_
      have hl : Continuous M.lineL := by unfold lineL; fun_prop
      have hn : Continuous fun t : ℝ => t ^ M.θH * M.φH y :=
        (Real.continuous_rpow_const hθH.1.le).mul continuous_const
      have hd : Continuous fun t : ℝ => M.den (M.lineL t) t y :=
        (((Real.continuous_rpow_const hθL.1.le).comp hl).mul continuous_const).add hn
      exact hn.continuousOn.div hd.continuousOn fun t ht =>
        (hA.den_pos (hA.lineL_pos ht.2) ht.1 y).ne'
  exact (((key _ hA.probR).const_smul M.NR).add ((key _ hA.probP).const_smul M.NP)).sub
    (continuousOn_id.mul continuousOn_const)

/-- Near the low end of the resource line the excess demand for high quality is positive: for
every `0 < s ≤ (N^R + N^P)/x_H` some `t ∈ (0, s)` has `excessH t > 0`.

Derived here: on the line the high-quality share is at least `t^{θ_H} g(y)` for a fixed positive
`g`, and `t^{θ_H}` dominates `t x_H` near `0` since `θ_H < 1`. -/
theorem exists_excessH_pos {s : ℝ} (hs : 0 < s) (hsW : s ≤ (M.NR + M.NP) / M.xH) :
    ∃ t ∈ Ioo 0 s, 0 < M.excessH t := by
  have := hA.probR
  have := hA.probP
  have hθL := hA.θL_mem
  have hθH := hA.θH_mem
  have hW : 0 < M.NR + M.NP := add_pos hA.NR_pos hA.NP_pos
  set A := ((M.NR + M.NP) / M.xL) ^ M.θL with hAdef
  set B := ((M.NR + M.NP) / M.xH) ^ M.θH with hBdef
  have hA0 : 0 < A := rpow_pos_of_pos (div_pos hW hA.xL_pos) _
  have hB0 : 0 < B := rpow_pos_of_pos (div_pos hW hA.xH_pos) _
  set g : ℝ → ℝ := fun y => M.φH y / (A * M.φL y + B * M.φH y) with hgdef
  have hgden : ∀ y, 0 < A * M.φL y + B * M.φH y := fun y =>
    add_pos (mul_pos hA0 (hA.φL_pos y)) (mul_pos hB0 (hA.φH_pos y))
  have hg0 : ∀ y, 0 < g y := fun y => div_pos (hA.φH_pos y) (hgden y)
  have hgb : ∀ y, |g y| ≤ 1 / B := fun y => by
    rw [abs_of_pos (hg0 y), hgdef]
    rw [div_le_div_iff₀ (hgden y) hB0]
    nlinarith [mul_pos hA0 (hA.φL_pos y)]
  have hgc : Continuous g :=
    hA.φH_cont.div ((continuous_const.mul hA.φL_cont).add (continuous_const.mul hA.φH_cont))
      fun y => (hgden y).ne'
  have hcR := integral_pos_of_pos (μ := M.GR) hgc hgb hg0
  have hcP := integral_pos_of_pos (μ := M.GP) hgc hgb hg0
  set K := M.NR * ∫ y, g y ∂M.GR + M.NP * ∫ y, g y ∂M.GP with hKdef
  have hK : 0 < K := add_pos (mul_pos hA.NR_pos hcR) (mul_pos hA.NP_pos hcP)
  -- the lower bound on the share along the line
  have hshare : ∀ t ∈ Ioo 0 ((M.NR + M.NP) / M.xH), ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
      t ^ M.θH * ∫ y, g y ∂μ ≤ ∫ y, M.shareH (M.lineL t) t y ∂μ := by
    intro t ht μ _
    have hl := hA.lineL_pos ht.2
    have hlle : M.lineL t ≤ (M.NR + M.NP) / M.xL := by
      unfold lineL
      exact div_le_div_of_nonneg_right (by nlinarith [ht.1, hA.xH_pos]) hA.xL_pos.le
    have hpow1 : M.lineL t ^ M.θL ≤ A := rpow_le_rpow hl.le hlle hθL.1.le
    have hpow2 : t ^ M.θH ≤ B := rpow_le_rpow ht.1.le ht.2.le hθH.1.le
    rw [← integral_const_mul]
    refine integral_mono (integrable_of_bdd (continuous_const.mul hgc) (C := t ^ M.θH * (1 / B))
      (fun y => by
        rw [abs_mul, abs_of_pos (rpow_pos_of_pos ht.1 _)]
        exact mul_le_mul_of_nonneg_left (hgb y) (rpow_pos_of_pos ht.1 _).le))
      (integrable_of_bdd (hA.continuous_shareH hl ht.1) (C := 1) (fun y => by
        rw [abs_of_pos (hA.shareH_mem_Ioo hl ht.1 y).1]
        exact (hA.shareH_mem_Ioo hl ht.1 y).2.le)) fun y => ?_
    simp only [hgdef, shareH, den]
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_left (mul_pos (rpow_pos_of_pos ht.1 _) (hA.φH_pos y)).le
      (add_pos (mul_pos (rpow_pos_of_pos hl _) (hA.φL_pos y))
        (mul_pos (rpow_pos_of_pos ht.1 _) (hA.φH_pos y))) ?_
    exact add_le_add (mul_le_mul_of_nonneg_right hpow1 (hA.φL_pos y).le)
      (mul_le_mul_of_nonneg_right hpow2 (hA.φH_pos y).le)
  -- choose `t` small
  have h1 : Tendsto (fun t : ℝ => t ^ (1 - M.θH) * M.xH) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ => t ^ (1 - M.θH) * M.xH :=
      (Real.continuous_rpow_const (by linarith [hθH.2] : (0 : ℝ) ≤ 1 - M.θH)).mul
        continuous_const
    have := hc.tendsto 0
    simpa [Real.zero_rpow (by linarith [hθH.2] : (1 - M.θH) ≠ 0)] using this
  have h1' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (1 - M.θH) * M.xH < K :=
    nhdsWithin_le_nhds (h1.eventually (gt_mem_nhds hK))
  obtain ⟨t, hlt, hts⟩ := (h1'.and (Ioo_mem_nhdsGT hs)).exists
  refine ⟨t, hts, ?_⟩
  have htW : t ∈ Ioo 0 ((M.NR + M.NP) / M.xH) := ⟨hts.1, hts.2.trans_le hsW⟩
  have hR := hshare t htW M.GR hA.probR
  have hP := hshare t htW M.GP hA.probP
  have hsplit : t * M.xH = t ^ M.θH * (t ^ (1 - M.θH) * M.xH) := by
    rw [← mul_assoc, ← Real.rpow_add hts.1]; simp
  have htpos := rpow_pos_of_pos hts.1 M.θH
  unfold excessH
  rw [hsplit]
  nlinarith [mul_lt_mul_of_pos_left hlt htpos, mul_le_mul_of_nonneg_left hR hA.NR_pos.le,
    mul_le_mul_of_nonneg_left hP hA.NP_pos.le]

/-- **The tariff with rebate induces entry of high-quality and exit of low-quality firms
(Part 3).** Let `(n̄_L, n̄_H)` be the integrated equilibrium, taken as the unique solution of the
integrated equilibrium conditions. Every tariff equilibrium `(n_L, n_H, r)` with `T > 0` has
`n_H > n̄_H` and `n_L < n̄_L`.

Derived here: both lie on the resource line `n_L x_L + n_H x_H = N^R + N^P`; the untaxed excess
demand for high quality is zero exactly at the integrated equilibrium, positive near the low end
and, by Part 2, negative at the tariff equilibrium; the intermediate value theorem and uniqueness
place the tariff equilibrium above the integrated one. That the integrated equilibrium exists
and is unique is the separate autarky result, taken here as the hypotheses `hbar` and `huniq`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and
international trade", Journal of Political Economy 119 (2011), 721–765, Section VI, p. 748
("the tariff induces entry of firms producing high-quality goods in R and exit by firms
producing low-quality goods in P"). -/
theorem lt_of_isTariffEq {T nL nH r nbL nbH : ℝ} (hT : 0 < T) (heq : M.IsTariffEq T nL nH r)
    (hbar : M.IsIntegratedEq nbL nbH)
    (huniq : ∀ mL mH, M.IsIntegratedEq mL mH → mL = nbL ∧ mH = nbH) :
    nbH < nH ∧ nL < nbL := by
  have := hA.probR
  have := hA.probP
  set W := M.NR + M.NP with hWdef
  have hxL := hA.xL_pos
  have hxH := hA.xH_pos
  have hres := hA.resource_identity heq
  obtain ⟨hL, hH, hr, -, h2⟩ := heq
  have hnL : nL = M.lineL nH := by
    unfold lineL; field_simp; linarith
  have hnHW : nH < W / M.xH := by
    rw [lt_div_iff₀ hxH]; nlinarith [mul_pos hL hxL]
  -- the excess demand is negative at the tariff equilibrium
  have hneg : M.excessH nH < 0 := by
    have hlt := integral_lt_integral_of_lt (μ := M.GR) (f := M.shareH nL nH)
      (g := fun y => 1 - M.taxedShareL T r nL nH y) (hA.continuous_shareH hL hH)
      (continuous_const.sub (hA.continuous_taxedShareL T r hL hH)) (C := 1)
      (fun y => by
        rw [abs_of_pos (hA.shareH_mem_Ioo hL hH y).1]; exact (hA.shareH_mem_Ioo hL hH y).2.le)
      (fun y => by
        have := hA.taxedShareL_mem_Ioo T r hL hH y
        rw [abs_of_pos (by linarith [this.2])]; linarith [this.1])
      (fun y => by
        have h := hA.taxedShareL_lt_shareL hT hL hH hr y
        have h' := hA.shareL_add_shareH hL hH y
        linarith)
    unfold excessH
    rw [← hnL]
    unfold taxedShareH at h2
    nlinarith [mul_lt_mul_of_pos_left hlt hA.NR_pos]
  -- the integrated equilibrium lies on the line with zero excess demand
  obtain ⟨hbL, hbH, hb1, hb2⟩ := isIntegratedEq_iff.mp hbar
  have hbres : nbL * M.xL + nbH * M.xH = W := by
    have eR := hA.integral_shareL_add_shareH (μ := M.GR) hbL hbH
    have eP := hA.integral_shareL_add_shareH (μ := M.GP) hbL hbH
    rw [hb1, hb2]; linear_combination M.NR * eR + M.NP * eP
  have hnbL : nbL = M.lineL nbH := by unfold lineL; field_simp; linarith
  have hzero : M.excessH nbH = 0 := by unfold excessH; rw [← hnbL, ← hb2]; ring
  -- a zero on the open line is the integrated equilibrium
  have hzero_imp : ∀ t ∈ Ioo 0 (W / M.xH), M.excessH t = 0 → t = nbH := by
    intro t ht hz
    have hl := hA.lineL_pos ht.2
    refine (huniq _ _ (isIntegratedEq_iff.mpr ⟨hl, ht.1, ?_, ?_⟩)).2
    · have eR := hA.integral_shareL_add_shareH (μ := M.GR) hl ht.1
      have eP := hA.integral_shareL_add_shareH (μ := M.GP) hl ht.1
      unfold excessH at hz
      have : M.lineL t * M.xL = W - t * M.xH := by unfold lineL; field_simp; rfl
      rw [this, hWdef]; linear_combination hz - M.NR * eR - M.NP * eP
    · unfold excessH at hz; linarith
  -- the comparison
  have hHlt : nbH < nH := by
    by_contra hcon
    push Not at hcon
    have hne : nH ≠ nbH := fun h => by rw [h, hzero] at hneg; exact lt_irrefl _ hneg
    have hlt : nH < nbH := lt_of_le_of_ne hcon hne
    obtain ⟨t0, ht0, hpos⟩ := hA.exists_excessH_pos hH hnHW.le
    have hcont : ContinuousOn M.excessH (Icc t0 nH) :=
      hA.continuousOn_excessH.mono fun t ht => ⟨ht0.1.trans_le ht.1, ht.2.trans_lt hnHW⟩
    obtain ⟨t, htI, htz⟩ := intermediate_value_Icc' ht0.2.le hcont ⟨hneg.le, hpos.le⟩
    have := hzero_imp t ⟨ht0.1.trans_le htI.1, htI.2.trans_lt hnHW⟩ htz
    linarith [htI.2]
  refine ⟨hHlt, ?_⟩
  rw [hnL, hnbL]
  unfold lineL
  exact div_lt_div_of_pos_right (by nlinarith) hxL

end Assumptions

end Model

end Domains.Economics.Trade.TariffRebate
