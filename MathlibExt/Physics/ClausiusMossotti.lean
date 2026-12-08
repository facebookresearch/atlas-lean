/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# The Clausius–Mossotti relation

With positive density and vacuum permittivity and a nonzero macroscopic field, the Lorentz
local-field and constitutive relations imply both dielectric formulas when `N α ≠ 3`.
At `N α = 3`, positive density and vacuum permittivity rule out a nonzero-field solution
of the Lorentz local-field relation. The dilute-limit remainder is of order `x ^ 2` near zero.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 11-4, Eqs. (11.24)–(11.25), and Section 11-5,
Eqs. (11.26)–(11.29).
-/

open Asymptotics Filter Topology

namespace MathlibExt.Physics

/-- Let `ε₀ > 0` be the vacuum permittivity, `N > 0` the number of molecules per unit volume, and
`α` the molecular polarizability in the convention `p = α ε₀ E_local`, so that `α` has the
dimension of a volume. Let the (scalar) polarization `P` and macroscopic field `E ≠ 0` satisfy the
Lorentz local-field relation `P = N α ε₀ (E + P / (3 ε₀))` and the constitutive relation
`P = (κ - 1) ε₀ E` of the dielectric constant `κ`.

* If `N α ≠ 3`, then `κ - 1 = N α / (1 - N α / 3)`, equivalently `(κ - 1) / (κ + 2) = N α / 3`.
* If `N α = 3`, no pair `(P, E)` with `E ≠ 0` satisfies the local-field relation.
* In the dilute limit, `x / (1 - x / 3) = x + O(x ^ 2)` as `x = N α → 0`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 11-4, Eqs. (11.24)–(11.25), and Section 11-5,
Eqs. (11.26)–(11.29). -/
public theorem clausius_mossotti :
    (∀ {N α ε₀ P E κ : ℝ}, 0 < N → 0 < ε₀ → E ≠ 0 → P = N * α * ε₀ * (E + P / (3 * ε₀)) →
      P = (κ - 1) * ε₀ * E → N * α ≠ 3 →
        κ - 1 = N * α / (1 - N * α / 3) ∧ (κ - 1) / (κ + 2) = N * α / 3) ∧
    (∀ {N α ε₀ : ℝ}, 0 < N → 0 < ε₀ → N * α = 3 →
      ¬ ∃ P E : ℝ, E ≠ 0 ∧ P = N * α * ε₀ * (E + P / (3 * ε₀))) ∧
    (fun x : ℝ => x / (1 - x / 3) - x) =O[𝓝 0] fun x : ℝ => x ^ 2
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro N α ε₀ P E κ _hN hε₀ hE hlocal hconstit hcritical
    have hε : ε₀ ≠ 0 := ne_of_gt hε₀
    rw [hconstit] at hlocal
    field_simp [hε] at hlocal
    have hbalance : 3 * (κ - 1) = N * α * (κ + 2) := by
      nlinarith [hlocal]
    have hden : 1 - N * α / 3 ≠ 0 := by
      intro h
      apply hcritical
      linarith
    have hk : κ + 2 ≠ 0 := by
      intro h
      rw [h] at hbalance
      linarith
    constructor
    · apply (eq_div_iff hden).2
      nlinarith [hbalance]
    · apply (div_eq_iff hk).2
      nlinarith [hbalance]
  · intro N α ε₀ _hN hε₀ hcritical
    rintro ⟨P, E, hE, hlocal⟩
    rw [hcritical] at hlocal
    have hε : ε₀ ≠ 0 := ne_of_gt hε₀
    field_simp [hε] at hlocal
    have hzero : ε₀ * E = 0 := by nlinarith [hlocal]
    exact (mul_ne_zero hε hE) hzero
  · have hlim : Tendsto (fun x : ℝ => (3 - x)⁻¹) (𝓝 0) (𝓝 (3 : ℝ)⁻¹) := by
      simpa using (tendsto_const_nhds.sub tendsto_id).inv₀
        (by norm_num : (3 : ℝ) - 0 ≠ 0)
    have hbound := (isBigO_refl (fun x : ℝ => x ^ 2) (𝓝 0)).mul (hlim.isBigO_one ℝ)
    apply hbound.congr' ?_ ?_
    · filter_upwards [eventually_ne_nhds (by norm_num : (0 : ℝ) ≠ 3)] with x hx
      have hden : 1 - x / 3 ≠ 0 := by
        intro h
        apply hx
        linarith
      have hthree : 3 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      field_simp
      ring
    · filter_upwards [] with x
      simp

end MathlibExt.Physics
