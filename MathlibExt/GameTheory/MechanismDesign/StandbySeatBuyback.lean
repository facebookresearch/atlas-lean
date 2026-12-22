/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Voluntary seat repurchases with a binding standby offer -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.StandbySeatBuyback
open MeasureTheory

/-- **Revenue and surplus from a voluntary ticket buyback.** A holder values the seat
uniformly on $[0,V]$ and surrenders it for rebate $r$ when its realized value is at most
$r$. A standby passenger then pays $w$ for it and values it at $w$. In selling the original
ticket the operator can collect fraction $a$ of the expected improvement over a ticket
without the buyback. The first account is incremental profit, including resale proceeds
and the rebate; the second is incremental social surplus, excluding transfer payments.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 271, compares benefits and costs.
The voluntary buyback and primary-price capture accounts are defined here. -/
def accounts (V w a r : ℝ) :=
  (a * (∫ x in (0 : ℝ)..r, r - x) / V + (w - r) * r / V, (∫ x in (0 : ℝ)..r, w - x) / V)

/-- **Capturing the option premium raises the optimal buyback toward efficiency.** Assume
$0<w<V$, $0≤a≤1$ and rebates restricted to $[0,V]$. Profit is uniquely maximized at
$r=w/(2-a)$. Its gap to any other rebate $s$ is $(2-a)(s-r)^2/(2V)$. The efficient
rebate is $w$, and lost social surplus at the private optimum is $(w-r)^2/(2V)$; it
vanishes exactly at full capture. Across all capture fractions the possible optimal
rebates are precisely $[w/2,w]$. An observed optimum in this interval determines the
fraction uniquely as $2-w/r$. There is no ex post random rationing among standby buyers.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 271, discusses surplus.
The option-value capture, distortion and inverse observations are proved here. -/
theorem rebate (V w : ℝ) (standby : 0 < w) (rangeW : w < V) :
    let I := Set.Icc (0 : ℝ) V; let P := fun a s => (accounts V w a s).1
    let W := fun s => (accounts V w 0 s).2; let R := fun a : ℝ => w / (2 - a)
    (∀ a ∈ Set.Icc (0 : ℝ) 1, R a ∈ I ∧ (∀ s, P a (R a) - P a s=(2 - a) * (s - R a) ^ 2 / (2 * V)) ∧
      (∀ s, W w - W s=(s - w) ^ 2 / (2 * V)) ∧ (W (R a)=W w ↔ a=1)) ∧
      (∀ r : ℝ, (∃ a ∈ Set.Icc (0 : ℝ) 1, R a=r) ↔ r ∈ Set.Icc (w / 2) w) ∧
      ∀ r ∈ Set.Icc (w / 2) w,∀ a ∈ Set.Icc (0 : ℝ) 1, R a=r ↔ a=2 - w / r := by
  intro I P W R
  have vp := standby.trans rangeW
  have area s v : (∫ x in (0 : ℝ)..s, v - x)=v * s - s ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => v) (g := fun x : ℝ => x)
      (continuous_const.intervalIntegrable ..)
      (continuous_id.intervalIntegrable ..), intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]; ring
  have profit a s : P a s=(w * s - (2 - a) * s ^ 2 / 2) / V := by
    dsimp [P, accounts]; rw [area]; ring
  have welfare s : W w - W s=(s - w) ^ 2 / (2 * V) := by dsimp [W, accounts]; rw [area, area]; ring
  have win a (ha : a ∈ Set.Icc (0 : ℝ) 1) : R a ∈ Set.Icc (w / 2) w := by
    have den : 0 < 2 - a := by linarith [ha.2]
    exact ⟨(le_div_iff₀ den).2 (by nlinarith only [mul_nonneg standby.le ha.1]),
      (div_le_iff₀ den).2 (by nlinarith only [mul_nonneg standby.le (sub_nonneg.mpr ha.2)])⟩
  have recover r (hr : r ∈ Set.Icc (w / 2) w) a (ha : a ∈ Set.Icc (0 : ℝ) 1) :
      R a=r ↔ a=2 - w / r := by
    have pr : 0 < r := by linarith [hr.1]
    have den : 0 < 2 - a := by linarith [ha.2]
    rw [show a=2 - w / r ↔ w / r=2 - a by constructor <;> intro h <;> linarith only [h]]
    dsimp [R]; rw [div_eq_iff den.ne', div_eq_iff pr.ne']
    constructor <;> intro h <;> linarith only [h]
  refine ⟨?_, ?_, recover⟩
  · intro a ha; have den : 0 < 2 - a := by linarith [ha.2]
    have clear := div_mul_cancel₀ w den.ne'
    change R a * (2 - a)=w at clear
    refine ⟨⟨(by linarith [standby] : 0 ≤ w / 2).trans (win a ha).1, (win a ha).2.trans rangeW.le⟩,
      ?_, welfare, ?_⟩
    · intro s; rw [profit, profit]; dsimp [R]; field_simp [den.ne', vp.ne']; ring
    · constructor
      · intro eq; have sq := welfare (R a); rw [eq, sub_self, eq_comm, div_eq_zero_iff] at sq
        have v := sq_eq_zero_iff.mp (sq.resolve_right (show 2 * V ≠ 0 by positivity))
        rw [sub_eq_zero.mp v] at clear; apply mul_left_cancel₀ standby.ne'
        linarith only [clear]
      · rintro rfl; norm_num [R]
  · intro r; constructor
    · rintro ⟨a, ha, rfl⟩; exact win a ha
    · intro hr; have pr : 0 < r := by linarith [hr.1]
      have ok : 2 - w / r ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · have h : w / r ≤ 2 := (div_le_iff₀ pr).2 (by linarith [hr.1]); linarith
        · have h : 1 ≤ w / r := (le_div_iff₀ pr).2 (by linarith [hr.2]); linarith
      exact ⟨_, ok, (recover r hr _ ok).2 rfl⟩

end MathlibExt.GameTheory.StandbySeatBuyback
