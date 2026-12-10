/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.DatalogMTL.BoundedData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rational-time stable model semantics: examples and boundaries

The last example is the time-dependent choice in Example 3.6 of Wałęga et al.: *every* subset
of the rational timeline gives a stable way to split the two mutually default-negated atoms.
-/

namespace Cslib.Databases.DatalogMTL.Tests

private def point (q : ℚ) (hq : 0 ≤ q) : Window where
  lower := some (q, true)
  upper := some (q, true)
  nonempty := ⟨q, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  nonneg _ ht := hq.trans (ht.1.elim le_of_lt fun h => h.2.le)

private theorem mem_point {q t : ℚ} {hq : 0 ≤ q} : t ∈ (point q hq).toInterval ↔ t = q := by
  constructor
  · intro h
    exact le_antisymm (h.2.elim le_of_lt fun e => e.2.le) (h.1.elim le_of_lt fun e => e.2.le)
  · rintro rfl
    exact ⟨Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

private def posRay : Window where
  lower := some (0, false)
  upper := none
  nonempty := ⟨1, Or.inl (by norm_num), trivial⟩
  nonneg _ ht := ht.1.elim le_of_lt fun e => nomatch e.1

example (q : ℚ) : q ∈ posRay.toInterval ↔ 0 < q := by
  change ((0 < q ∨ (false = true ∧ 0 = q)) ∧ True) ↔ _
  simp

private def atZero : Interpretation := fun t => {p | p = 0 ∧ t = 0}

-- Past and future are not interchangeable: the event at zero is one unit in the past at t=1.
example : (Metric.pastSome (point 1 (by norm_num)) (.atom 0)).Holds atZero 1 ∧
    ¬ (Metric.futureSome (point 1 (by norm_num)) (.atom 0)).Holds atZero 1 := by
  refine ⟨⟨0, mem_point.2 (by norm_num), rfl, rfl⟩, ?_⟩
  rintro ⟨s, hs, _, e⟩
  have dist := mem_point.1 hs
  change s = 0 at e
  linarith

example : (Metric.futureAll (point 1 (by norm_num)) (.atom 0)).Holds atZero (-1) ∧
    ¬ (Metric.pastAll (point 1 (by norm_num)) (.atom 0)).Holds atZero (-1) := by
  constructor
  · intro s hs
    have dist := mem_point.1 hs
    exact ⟨rfl, by linarith⟩
  · intro h
    have bad := h (-2) (mem_point.2 (by norm_num))
    exact (by norm_num : (-2 : ℚ) ≠ 0) bad.2

-- Since and until have no intermediate point at distance zero, even when their left side is false.
example (I : Interpretation) (t : ℚ) :
    (Metric.since (point 0 le_rfl) .bot .top).Holds I t ∧
    (Metric.until (point 0 le_rfl) .bot .top).Holds I t := by
  constructor <;> exact ⟨t, mem_point.2 (sub_self _), trivial, fun _ h₁ h₂ => (lt_asymm h₁ h₂)⟩

-- A right operand true only at time zero witnesses since but not until at time one. The left
-- operand is false at both endpoints and true on the entire open interval between them.
example : let I : Interpretation := fun t => {p | (p = 0 ∧ t = 0) ∨ (p = 1 ∧ 0 < t ∧ t < 1)}
    (Metric.since (point 1 (by norm_num)) (.atom 1) (.atom 0)).Holds I 1 ∧
    ¬ (Metric.until (point 1 (by norm_num)) (.atom 1) (.atom 0)).Holds I 1 := by
  constructor
  · exact ⟨0, mem_point.2 (by norm_num), Or.inl ⟨rfl, rfl⟩,
      fun _ hl hr => Or.inr ⟨rfl, hl, hr⟩⟩
  · rintro ⟨s, hs, h, _⟩
    have dist := mem_point.1 hs
    rcases h with ⟨_, rfl⟩ | ⟨bad, _, _⟩
    · norm_num at dist
    · contradiction

-- At positive distance density makes the same false left side impossible.
example (I : Interpretation) (t : ℚ) : ¬ (Metric.until posRay .bot .top).Holds I t := by
  rintro ⟨s, hs, _, inter⟩
  have h : 0 < s - t := hs.1.elim id fun e => nomatch e.1
  obtain ⟨u, hu₁, hu₂⟩ := exists_between (sub_pos.mp h)
  exact inter u hu₁ hu₂

example : ¬ (Rule.mk (.futureAll posRay (.pastAll posRay .top)) [] []).Forward := fun h => h.1
example : ¬ (Rule.mk .top [] [.since posRay .top (.futureSome posRay .top)]).Forward := by
  intro h
  exact (h.2.2 (.since posRay .top (.futureSome posRay .top)) (by simp)).2

-- Finite open, half-open and closed intervals are legal. Equal ends must both be closed.
example : (decodeFact (0, (-1, 2, false), (1, 2, true))).isSome := by decide +kernel
example : (decodeFact (0, (-2, 4, true), (-1, 2, true))).isSome := by decide +kernel
example : (decodeFact (0, (-2, 4, false), (-1, 2, true))).isNone := by decide +kernel
example : (decodeFact (0, (0, 1, true), (-1, 2, true))).isNone := by decide +kernel
example : (decodeFact (0, (0, 0, true), (1, 2, true))).isNone := by decide +kernel

private def datum : Fact := ⟨0, -1, 1, false, true, Or.inl (by norm_num)⟩

example : (-(1 : ℚ)) ∉ datum.span.toInterval ∧ (1 / 3 : ℚ) ∈ datum.span.toInterval ∧
    (1 : ℚ) ∈ datum.span.toInterval := by
  change ¬ (above (some (-1, false)) (-1) ∧ below (some (1, true)) (-1)) ∧
    (above (some (-1, false)) (1 / 3) ∧ below (some (1, true)) (1 / 3)) ∧
    (above (some (-1, false)) 1 ∧ below (some (1, true)) 1)
  norm_num [above, below]

-- Facts must be true in here throughout the interval; truth everywhere in there is insufficient.
example : ¬ HTModel [] [datum] (fun _ => ∅) (fun _ => {0}) := by
  intro h
  have atHour := h.2.1 datum (by simp) (1 / 3) (by
    change above (some (-1, false)) (1 / 3) ∧ below (some (1, true)) (1 / 3)
    norm_num [above, below])
  exact atHour

example (P : List Rule) : ¬ HasStableModelOn P [(0, (0, 0, true), (1, 1, true))] := by
  rintro ⟨D, hD, _⟩
  have bad : decodeData [(0, (0, 0, true), (1, 1, true))] = none := rfl
  rw [bad] at hD
  contradiction

example (P : List Rule) (f g : Fact) (T : Interpretation) :
    Stable P [f, g, f] T ↔ Stable P [g, f] T :=
  stable_congr_data P (fun x => by simp [or_comm]) T

private def negRule (p q : ℕ) : Rule := ⟨.atom p, [], [.atom q]⟩

private theorem negRule_fires (p q : ℕ) (I T : Interpretation) (t : ℚ) :
    (negRule p q).FiresCorrectly I T t ↔ (q ∉ T t → p ∈ I t) := by
  simp [Rule.FiresCorrectly, negRule, Head.toMetric, Metric.Holds]

-- A default-negated atom true only there blocks the rule even in the here check.
example (t : ℚ) : (negRule 1 0).FiresCorrectly (fun _ => ∅) (fun _ => {0}) t :=
  (negRule_fires ..).2 fun h => (h rfl).elim

-- The there check is necessary: a positive constraint may fire only there.
example (t : ℚ) : let r : Rule := ⟨.bot, [.atom 0], []⟩
    r.FiresCorrectly (fun _ => ∅) (fun _ => {0}) t ∧
    ¬ r.FiresCorrectly (fun _ => {0}) (fun _ => {0}) t := by
  simp [Rule.FiresCorrectly, Head.toMetric, Metric.Holds]

private def splitWorld (A : Set ℚ) : Interpretation :=
  fun t => {p | (p = 0 ∧ t ∈ A) ∨ (p = 1 ∧ t ∉ A)}

example (A : Set ℚ) : Stable [negRule 0 1, negRule 1 0] [] (splitWorld A) := by
  classical
  constructor
  · refine ⟨le_rfl, by simp, ?_⟩
    intro r hr t
    have fires : r.FiresCorrectly (splitWorld A) (splitWorld A) t := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rw [negRule_fires] <;> simp [splitWorld]
    exact ⟨fires, fires⟩
  · intro H hm t p hp
    rcases hp with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · exact (negRule_fires 0 1 ..).1 (hm.2.2 (negRule 0 1) (by simp) t).1 (by simp [splitWorld, ha])
    · exact (negRule_fires 1 0 ..).1 (hm.2.2 (negRule 1 0) (by simp) t).1 (by simp [splitWorld, ha])

end Cslib.Databases.DatalogMTL.Tests
