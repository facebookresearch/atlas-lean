/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # The two ends of a sustainable audit-frequency band -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CostlyAuditBand
open Set

/-- **Continuation loss from a one-period deviation under costly monitoring.** An
active relationship earns gross flow $s$ before the audit cost. At frequency $a$ in
$[0,1]$ the current cost is $a$, a compliant participant raises a false alarm with
probability $a/4$, and deviation raises alarm probability by $a/2$. An alarm ends the
relationship at zero continuation value; discount by one half. Take compliant value
to be $(s-a)/(1-(1-a/4)/2)$. The incentive below is the discounted expected value
forfeited by the extra alarms, before subtracting the immediate deviation benefit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.5, p. 131, describes ending
cooperation after defection. The audit costs and noisy alarms are specified here. -/
def deterrent (s a : ℝ) := (1 / 2) * (a / 2) * ((s - a) / (1 - (1 - a / 4) / 2))

/-- **The sustainable audit interval identifies two unreported payoff parameters.**
Fix any strictly interior endpoints $0<l<h<1$. For real gross flow $s$ and real
immediate temptation $d$, deterrence holds exactly at the audit frequencies in
$[l,h]$, among all frequencies in $[0,1]$, if and only if $d=lh/2$ and
$s=l+h+lh/4$. Thus positive payoffs can realize any such band. The endpoints are
inferred from weak incentive compatibility; indifference need not be reported.
Below the band the test misses too often, while above it paying for the tests makes
continuing too unattractive. Permanent exit is a feature of the stipulated contract.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.5, p. 131, concerns a punishment
trigger. The inverse payoff calibration from the bounded audit band is derived here. -/
theorem band (l h : ℝ) (inside : 0 < l ∧ l < h ∧ h < 1) (s d : ℝ) :
    (∀ a ∈ Icc (0 : ℝ) 1, d≤deterrent s a ↔ a ∈ Icc l h) ↔ d=l * h / 2 ∧ s=l + h + l * h / 4 := by
  let G := fun a : ℝ => a * (s - a) - 2 * d * (1 + a / 4)
  have sign a (a0 : 0≤a) : d≤deterrent s a ↔ 0≤G a := by
    dsimp [deterrent, G]; have z : 0<1 - (1 - a / 4) / 2 := by linarith
    rw [← mul_div_assoc, le_div_iff₀ z]; constructor <;> intro e <;> linarith only [e]
  have cl : IsClosed {a : ℝ | G a≤0} := isClosed_le (by dsimp [G]; fun_prop) continuous_const
  constructor
  · intro obs
    have below : Ioo (0 : ℝ) l ⊆ {a | G a≤0} := by
      intro a ha; have legal : a ∈ Icc (0 : ℝ) 1 :=
        ⟨ha.1.le, (ha.2.trans (inside.2.1.trans inside.2.2)).le⟩
      change G a≤0; apply le_of_lt; apply lt_of_not_ge; intro v
      exact ha.2.not_ge ((obs a legal).1 ((sign a ha.1.le).2 v)).1
    have above : Ioo h 1 ⊆ {a | G a≤0} := by
      intro a ha; have legal : a ∈ Icc (0 : ℝ) 1 :=
        ⟨(inside.1.trans (inside.2.1.trans ha.1)).le, ha.2.le⟩
      change G a≤0; apply le_of_lt; apply lt_of_not_ge; intro v
      exact ha.1.not_ge ((obs a legal).1 ((sign a legal.1).2 v)).2
    have L : l ∈ closure (Ioo 0 l) := by
      rw [closure_Ioo inside.1.ne]; exact ⟨inside.1.le, le_rfl⟩
    have H : h ∈ closure (Ioo h 1) := by
      rw [closure_Ioo inside.2.2.ne]; exact ⟨le_rfl, inside.2.2.le⟩
    have atL : G l=0 := le_antisymm (cl.closure_subset_iff.mpr below L)
      ((sign l inside.1.le).1 ((obs l ⟨inside.1.le, (inside.2.1.trans inside.2.2).le⟩).2
        ⟨le_rfl, inside.2.1.le⟩))
    have ph := inside.1.trans inside.2.1
    have atH : G h=0 := le_antisymm (cl.closure_subset_iff.mpr above H)
      ((sign h ph.le).1 ((obs h ⟨ph.le, inside.2.2.le⟩).2 ⟨inside.2.1.le, le_rfl⟩))
    dsimp [G] at atL atH
    have eq : (l - h) * (s - d / 2 - l - h)=0 := by linear_combination atL - atH
    have v := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr inside.2.1.ne)
    have t : d=l * h / 2 := by linear_combination l / 2 * v - atL / 2
    exact ⟨t, by linarith only [t, v]⟩
  · rintro ⟨rfl, rfl⟩ a ha; rw [sign a ha.1]
    have eq : G a=(a - l) * (h - a) := by dsimp [G]; ring
    rw [eq]; constructor
    · intro nn; rcases mul_nonneg_iff.mp nn with v|v
      · exact ⟨by linarith only [v.1], by linarith only [v.2]⟩
      · exfalso; linarith only [v.1, v.2, inside.2.1]
    · intro w; exact mul_nonneg (sub_nonneg.mpr w.1) (sub_nonneg.mpr w.2)

end MathlibExt.GameTheory.CostlyAuditBand
