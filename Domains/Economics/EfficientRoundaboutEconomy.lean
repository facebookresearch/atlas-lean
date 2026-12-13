/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# TFP of the efficient roundabout economy

A single sector produces `Y = a * X ^ (1 - α) * L ^ α` from intermediate goods
`X` and labor `L > 0`, with `a > 0` and `α ∈ (0, 1)`; output is either consumed
or used as the intermediate good, `C + X = Y`, with labor fixed. The efficient
allocation maximizes consumption `C = Y - X` over `X ≥ 0`. It is unique, with
intermediate share `X = (1 - α) * Y` and consumption share `C = α * Y`. Its TFP
is `A = C / L = α * (1 - α) ^ ((1 - α) / α) * a ^ (1 / α)`, so the log-log
derivative with respect to `a` is `1 / α`: for `g(u) = log A(e ^ u)`,
`g'(u) = 1 / α` for all `u`.

The proof maximizes `C(X) = a * L ^ α * X ^ (1 - α) - X` over `X ≥ 0` by
Mathlib's Bernoulli inequality for real exponents in `(0, 1)`
(`rpow_one_add_le_one_add_mul_self`, with the strict form
`rpow_one_add_lt_one_add_mul_self` for uniqueness); the log-log derivative is
a direct computation.

## Main results

* `output`: Cobb–Douglas output in intermediate goods and labor.
* `consumption`: output net of the intermediate input.
* `efficientTFP`: TFP of the efficient allocation.
* `IsEfficient`: the global consumption maximum over nonnegative inputs.
* `efficientRoundaboutEconomy_tfp`: the efficient allocation is unique, has
  intermediate share `X = (1 - α) * Y` and consumption share `C = α * Y` with
  `C / L = efficientTFP a α`, and log-log derivative `1 / α` in `a`.

## References

Source: S. Bigio and J. La'O, "Distortions in production networks",
The Quarterly Journal of Economics 135(4):2187–2253, 2020,
https://doi.org/10.1093/qje/qjaa018: Section 6.4, the efficient roundabout economy,
equations (30)–(31), after Basu (1995) and Jones (2011, 2013). Locators are to the
working paper of April 22, 2020, with page numbers as printed. Page 34.
-/

@[expose] public section

namespace WantedExt.Economics.EfficientRoundaboutEconomyWanted

noncomputable def output (a α L X : ℝ) : ℝ :=
  a * X ^ (1 - α) * L ^ α

noncomputable def consumption (a α L X : ℝ) : ℝ :=
  output a α L X - X

noncomputable def efficientTFP (a α : ℝ) : ℝ :=
  α * (1 - α) ^ ((1 - α) / α) * a ^ (1 / α)

def IsEfficient (a α L X : ℝ) : Prop :=
  0 ≤ X ∧ ∀ X' : ℝ, 0 ≤ X' → consumption a α L X' ≤ consumption a α L X

/-- The efficient intermediate input `(a * L ^ α * (1 - α)) ^ (1 / α)`. -/
private noncomputable def Xstar (a α L : ℝ) : ℝ :=
  (a * L ^ α * (1 - α)) ^ (1 / α)

/-- The efficient intermediate input is positive. -/
private theorem Xstar_pos (a α L : ℝ) (ha : 0 < a) (hα₁ : α < 1)
    (hL : 0 < L) : 0 < Xstar a α L := by
  unfold Xstar
  exact Real.rpow_pos_of_pos
    (mul_pos (mul_pos ha (Real.rpow_pos_of_pos hL α)) (sub_pos.mpr hα₁)) _

/-- The efficient intermediate input raised to `α` recovers `a * L ^ α * (1 - α)`. -/
private theorem Xstar_rpow (a α L : ℝ) (ha : 0 < a) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hL : 0 < L) : (Xstar a α L) ^ α = a * L ^ α * (1 - α) := by
  have hαne : α ≠ 0 := ne_of_gt hα₀
  have hbase : (0 : ℝ) ≤ a * L ^ α * (1 - α) :=
    le_of_lt (mul_pos (mul_pos ha (Real.rpow_pos_of_pos hL α)) (sub_pos.mpr hα₁))
  unfold Xstar
  rw [← Real.rpow_mul hbase, div_mul_cancel₀ _ hαne, Real.rpow_one]

/-- The efficient input takes the intermediate share `(1 - α)` of its own output. -/
private theorem Xstar_share (a α L : ℝ) (ha : 0 < a) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hL : 0 < L) :
    (1 - α) * ((a * L ^ α) * (Xstar a α L) ^ (1 - α)) = Xstar a α L := by
  have hXs : 0 < Xstar a α L := Xstar_pos a α L ha hα₁ hL
  have hXsa : (Xstar a α L) ^ α = a * L ^ α * (1 - α) :=
    Xstar_rpow a α L ha hα₀ hα₁ hL
  have hexp1 : α + (1 - α) = (1 : ℝ) := by ring
  have hmul : (Xstar a α L) ^ α * (Xstar a α L) ^ (1 - α) = Xstar a α L := by
    rw [← Real.rpow_add hXs, hexp1, Real.rpow_one]
  calc (1 - α) * ((a * L ^ α) * (Xstar a α L) ^ (1 - α))
      = (a * L ^ α * (1 - α)) * (Xstar a α L) ^ (1 - α) := by ring
    _ = (Xstar a α L) ^ α * (Xstar a α L) ^ (1 - α) := by rw [hXsa]
    _ = Xstar a α L := hmul

/-- Consumption at any nonnegative input is at most consumption at the efficient
input, with equality only at the efficient input. -/
private theorem consumption_le_Xstar (a α L X : ℝ) (ha : 0 < a) (hα₀ : 0 < α)
    (hα₁ : α < 1) (hL : 0 < L) (hX : 0 ≤ X) :
    consumption a α L X ≤ consumption a α L (Xstar a α L) ∧
      (consumption a α L X = consumption a α L (Xstar a α L) →
        X = Xstar a α L) := by
  have hXs : 0 < Xstar a α L := Xstar_pos a α L ha hα₁ hL
  have hXsne : Xstar a α L ≠ 0 := ne_of_gt hXs
  have hkey : (1 - α) * ((a * L ^ α) * (Xstar a α L) ^ (1 - α)) =
      Xstar a α L :=
    Xstar_share a α L ha hα₀ hα₁ hL
  have hC : ∀ Z : ℝ, consumption a α L Z = (a * L ^ α) * Z ^ (1 - α) - Z := by
    intro Z
    unfold consumption output
    ring
  set t : ℝ := X / Xstar a α L with htdef
  have ht_nonneg : (0 : ℝ) ≤ t := by
    rw [htdef]
    exact div_nonneg hX (le_of_lt hXs)
  have hXeq : X = t * Xstar a α L := by
    rw [htdef]
    exact (div_mul_cancel₀ X hXsne).symm
  have hXrpow : X ^ (1 - α) = t ^ (1 - α) * (Xstar a α L) ^ (1 - α) := by
    rw [hXeq, Real.mul_rpow ht_nonneg (le_of_lt hXs)]
  have hD : consumption a α L (Xstar a α L) - consumption a α L X
      = ((a * L ^ α) * (Xstar a α L) ^ (1 - α)) *
        (α + (1 - α) * t - t ^ (1 - α)) := by
    have h1 : consumption a α L (Xstar a α L)
        = ((a * L ^ α) * (Xstar a α L) ^ (1 - α)) - Xstar a α L := hC _
    have h2 : consumption a α L X
        = ((a * L ^ α) * (t ^ (1 - α) * (Xstar a α L) ^ (1 - α))) -
          (t * Xstar a α L) := by
      rw [hC, hXrpow, hXeq]
    rw [h1, h2]
    linear_combination (1 - t) * hkey
  have hkB : (0 : ℝ) < (a * L ^ α) * (Xstar a α L) ^ (1 - α) :=
    mul_pos (mul_pos ha (Real.rpow_pos_of_pos hL α))
      (Real.rpow_pos_of_pos hXs (1 - α))
  have htan : t ^ (1 - α) ≤ (1 - α) * t + (1 - (1 - α)) := by
    have hle := rpow_one_add_le_one_add_mul_self (s := t - 1) (p := 1 - α)
      (by linarith : (-1 : ℝ) ≤ t - 1) (le_of_lt (sub_pos.mpr hα₁))
      (le_of_lt (by linarith : (1 : ℝ) - α < 1))
    have h1ts : (1 : ℝ) + (t - 1) = t := by ring
    have hrhs : (1 : ℝ) + (1 - α) * (t - 1)
        = (1 - α) * t + (1 - (1 - α)) := by ring
    rw [h1ts, hrhs] at hle
    exact hle
  have h1α : (1 : ℝ) - (1 - α) = α := by ring
  rw [h1α] at htan
  have hS : (0 : ℝ) ≤ α + (1 - α) * t - t ^ (1 - α) := by linarith
  have hle : consumption a α L X ≤ consumption a α L (Xstar a α L) := by
    have hDnonneg : (0 : ℝ) ≤
        consumption a α L (Xstar a α L) - consumption a α L X := by
      rw [hD]
      exact mul_nonneg (le_of_lt hkB) hS
    linarith
  have heq : consumption a α L X = consumption a α L (Xstar a α L) →
      X = Xstar a α L := by
    intro heqCX
    have hD0 : consumption a α L (Xstar a α L) - consumption a α L X = 0 := by
      linarith
    rw [hD] at hD0
    have hS0 : α + (1 - α) * t - t ^ (1 - α) = 0 := by
      have hzero := mul_eq_zero.mp hD0
      rcases hzero with h | h
      · exact absurd h (ne_of_gt hkB)
      · exact h
    have hA : t ^ (1 - α) = (1 - α) * t + (1 - (1 - α)) := by
      rw [h1α]
      linarith
    have ht1 : t = 1 := by
      by_contra ht1
      have hlt := rpow_one_add_lt_one_add_mul_self (s := t - 1) (p := 1 - α)
        (by linarith : (-1 : ℝ) ≤ t - 1) (sub_ne_zero.mpr ht1)
        (sub_pos.mpr hα₁) (by linarith : (1 : ℝ) - α < 1)
      have h1ts : (1 : ℝ) + (t - 1) = t := by ring
      have hrhs : (1 : ℝ) + (1 - α) * (t - 1)
          = (1 - α) * t + (1 - (1 - α)) := by ring
      rw [h1ts, hrhs] at hlt
      exact ne_of_lt hlt hA
    have hXeq' : X = t * Xstar a α L := hXeq
    rw [ht1, one_mul] at hXeq'
    exact hXeq'
  exact ⟨hle, heq⟩

/-- **TFP of the efficient roundabout economy.**
A single sector produces `Y = a * X ^ (1 - α) * L ^ α` from intermediate goods `X`
and labor `L > 0`, with `a > 0` and `α ∈ (0, 1)`; output is either consumed or used
as the intermediate good, `C + X = Y`, with labor fixed. The efficient allocation
maximizes `C` over `X ≥ 0`. It is unique, with intermediate share `X = (1 - α) * Y`
and consumption share `C = α * Y`. Its TFP is
`A = C / L = α * (1 - α) ^ ((1 - α) / α) * a ^ (1 / α)`, so the log-log derivative
with respect to `a` is `1 / α`: for `g(u) = log A(e ^ u)`, `g'(u) = 1 / α` for all `u`.

Real powers are `Real.rpow` (`x ^ y` for `x y : ℝ`). Efficiency is the global maximum
of `C(X) = Y(X) - X` over `X ≥ 0`.

Source: S. Bigio and J. La'O, "Distortions in production networks",
The Quarterly Journal of Economics 135(4):2187–2253, 2020,
https://doi.org/10.1093/qje/qjaa018: Section 6.4, the efficient roundabout economy,
equations (30)–(31), after Basu (1995) and Jones (2011, 2013). Locators are to the
working paper of April 22, 2020, with page numbers as printed. Page 34. -/
public theorem efficientRoundaboutEconomy_tfp
    (a α L : ℝ) (ha : 0 < a) (hα₀ : 0 < α) (hα₁ : α < 1) (hL : 0 < L) :
    (∃! X, IsEfficient a α L X) ∧
    (∀ X Y C : ℝ, Y = output a α L X → C + X = Y → IsEfficient a α L X →
      X = (1 - α) * Y ∧ C = α * Y ∧ C / L = efficientTFP a α) ∧
    ∀ u : ℝ, deriv (fun u => Real.log (efficientTFP (Real.exp u) α)) u = 1 / α := by
  have hXs : 0 < Xstar a α L := Xstar_pos a α L ha hα₁ hL
  have hXseff : IsEfficient a α L (Xstar a α L) :=
    ⟨le_of_lt hXs,
      fun X' hX' => (consumption_le_Xstar a α L X' ha hα₀ hα₁ hL hX').1⟩
  have huniq : ∀ Y : ℝ, IsEfficient a α L Y → Y = Xstar a α L := by
    intro Y hY
    apply (consumption_le_Xstar a α L Y ha hα₀ hα₁ hL hY.1).2
    exact le_antisymm (hXseff.2 Y hY.1) (hY.2 _ (le_of_lt hXs))
  refine ⟨⟨Xstar a α L, hXseff, huniq⟩, ?_, ?_⟩
  · intro X Y C hY hC hXeff
    have hXeq : X = Xstar a α L := huniq X hXeff
    subst hXeq
    have hαne : α ≠ 0 := ne_of_gt hα₀
    have hβne : (1 : ℝ) - α ≠ 0 := ne_of_gt (sub_pos.mpr hα₁)
    have hLne : L ≠ 0 := ne_of_gt hL
    have hkey : (1 - α) * ((a * L ^ α) * (Xstar a α L) ^ (1 - α)) =
        Xstar a α L :=
      Xstar_share a α L ha hα₀ hα₁ hL
    have hYdef : Y = (a * L ^ α) * (Xstar a α L) ^ (1 - α) := by
      rw [hY]
      unfold output
      ring
    have hshare : Xstar a α L = (1 - α) * Y := by
      rw [hYdef]
      exact hkey.symm
    have hCeq : C = α * Y := by
      have hC' : C = Y - Xstar a α L := by linarith
      calc C = Y - Xstar a α L := hC'
        _ = Y - (1 - α) * Y := by rw [hshare]
        _ = α * Y := by ring
    have e1 : (a * L ^ α * (1 - α)) ^ (1 / α)
        = a ^ (1 / α) * L * (1 - α) ^ (1 / α) := by
      have hLrpow : (L ^ α) ^ (1 / α) = L := by
        rw [← Real.rpow_mul (le_of_lt hL), mul_one_div_cancel hαne, Real.rpow_one]
      rw [Real.mul_rpow (le_of_lt (mul_pos ha (Real.rpow_pos_of_pos hL α)))
        (le_of_lt (sub_pos.mpr hα₁)),
        Real.mul_rpow (le_of_lt ha) (Real.rpow_nonneg (le_of_lt hL) α), hLrpow]
    have hexp2 : (1 - α) / α + 1 = 1 / α := by
      field_simp
      ring
    have e2 : (1 - α) ^ (1 / α) = (1 - α) ^ ((1 - α) / α) * (1 - α) := by
      have hβpos : (0 : ℝ) < 1 - α := sub_pos.mpr hα₁
      calc (1 - α) ^ (1 / α) = (1 - α) ^ ((1 - α) / α + 1) := by rw [hexp2]
        _ = (1 - α) ^ ((1 - α) / α) * (1 - α) ^ (1 : ℝ) :=
          Real.rpow_add hβpos _ _
        _ = (1 - α) ^ ((1 - α) / α) * (1 - α) := by rw [Real.rpow_one]
    have hYval : Y = a ^ (1 / α) * L * (1 - α) ^ ((1 - α) / α) := by
      have hYXs : Y = Xstar a α L / (1 - α) := by
        rw [hYdef, eq_div_iff hβne]
        linear_combination hkey
      rw [hYXs]
      unfold Xstar
      rw [e1, e2]
      field_simp
    refine ⟨hshare, hCeq, ?_⟩
    unfold efficientTFP
    rw [hCeq, hYval]
    field_simp
  · intro u
    have hA₀ : (0 : ℝ) < α * (1 - α) ^ ((1 - α) / α) :=
      mul_pos hα₀ (Real.rpow_pos_of_pos (sub_pos.mpr hα₁) _)
    have hB : ∀ v : ℝ, (0 : ℝ) < (Real.exp v) ^ (1 / α) :=
      fun v => Real.rpow_pos_of_pos (Real.exp_pos v) _
    have hlog : ∀ v : ℝ, Real.log ((Real.exp v) ^ (1 / α)) = v / α := by
      intro v
      rw [Real.log_rpow (Real.exp_pos v), Real.log_exp]
      ring
    have hfun : (fun u => Real.log (efficientTFP (Real.exp u) α))
        = fun u => Real.log (α * (1 - α) ^ ((1 - α) / α)) + u / α := by
      funext v
      unfold efficientTFP
      rw [Real.log_mul (ne_of_gt hA₀) (ne_of_gt (hB v)), hlog]
    rw [hfun]
    have hderiv : HasDerivAt
        (fun u => Real.log (α * (1 - α) ^ ((1 - α) / α)) + u / α) (1 / α) u :=
      ((hasDerivAt_id u).div_const α).const_add _
    exact hderiv.deriv

end WantedExt.Economics.EfficientRoundaboutEconomyWanted
