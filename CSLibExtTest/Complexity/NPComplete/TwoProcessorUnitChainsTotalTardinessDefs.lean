/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardinessDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardiness

open PrecedenceUnitTaskTardiness (PrecedenceUnitTaskTardinessInstance Prec)
open SequencingToMinimizeWeightedTardiness (Task taskLength weight deadline)
open ChainsUnitTaskTardiness (IsChainLike)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PrecedenceUnitTaskTardinessInstance) :
    twoProcessorUnitChainsTotalTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorUnitChainsTotalTardinessFeasible i := by
  simp [twoProcessorUnitChainsTotalTardinessDec, bitDecode_bitEncode]

open ChainsUnitTaskTardiness (ImmediatePredecessor)

/-- Short name for the instance type. -/
private abbrev Inst : Type := PrecedenceUnitTaskTardinessInstance

/-- If every job ends by `H` and at most two run at each time before `H`, at most two run at
every time. -/
private theorem running_le (i : Inst) (σ : Task i.1 → ℕ) (H : ℕ)
    (hH : ∀ t, σ t + taskLength i.1 t ≤ H)
    (hsmall : ∀ u < H,
      (Finset.univ.filter fun t => σ t ≤ u ∧ u < σ t + taskLength i.1 t).card ≤ 2) :
    ∀ u, (Finset.univ.filter fun t => σ t ≤ u ∧ u < σ t + taskLength i.1 t).card ≤ 2 := by
  intro u
  by_cases hu : u < H
  · exact hsmall u hu
  · have : (Finset.univ.filter fun t => σ t ≤ u ∧ u < σ t + taskLength i.1 t) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun t _ h => by have := hH t; omega
    simp [this]

/-- Two unit jobs of weight `1` due at `1`, no precedence, total tardiness at most `0`. -/
private abbrev yes : Inst := (([(1, 1, 1), (1, 1, 1)], 0), [])

/-- Three such jobs. -/
private abbrev no : Inst := (([(1, 1, 1), (1, 1, 1), (1, 1, 1)], 0), [])

/-- The empty order is well formed when every job has length and weight `1`. -/
private theorem empty_wellFormed (l : List (ℕ × ℕ × ℕ)) (K : ℕ)
    (h : ∀ x ∈ l, x.1 = 1 ∧ x.2.1 = 1) :
    WellFormed ((l, K), []) :=
  ⟨h, by simp, { irrefl := by unfold Prec; simp, trans := by unfold Prec; simp },
    by unfold IsChainLike ImmediatePredecessor Prec; simp⟩

/-- Both jobs at time `0`: no tardiness. -/
private theorem yes_feasible : TwoProcessorUnitChainsTotalTardinessFeasible yes :=
  ⟨fun _ => 0, running_le _ _ 1 (by decide) (by decide), by unfold Prec; decide, by decide⟩

/-- The decision problem accepts `yes`; the bound `0` is allowed. -/
example : twoProcessorUnitChainsTotalTardinessDec (bitEncode yes) = true := by
  have hw : WellFormed yes := empty_wellFormed _ _ (by decide)
  simp [twoProcessorUnitChainsTotalTardinessDec, bitDecode_bitEncode, hw, yes_feasible]

/-- A job starting at time `1` or later is tardy by at least `1`, so total tardiness `0` puts all
three jobs at time `0`, but at most two run at a time. -/
private theorem no_infeasible : ¬ TwoProcessorUnitChainsTotalTardinessFeasible no := by
  rintro ⟨σ, hcap, -, hsum⟩
  have e : ∀ t, taskLength no.1 t = 1 ∧ weight no.1 t = 1 ∧ deadline no.1 t = 1 := by decide
  have hz : ∀ t, σ t = 0 := by
    intro t
    by_contra h
    have hmem : t ∈ Finset.univ.filter fun t => deadline no.1 t < σ t + taskLength no.1 t := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, (e t).1, (e t).2.2]
      omega
    have := Finset.single_le_sum (f := fun t => (σ t + taskLength no.1 t - deadline no.1 t) *
      weight no.1 t) (fun _ _ => Nat.zero_le _) hmem
    have h2 : (σ t + taskLength no.1 t - deadline no.1 t) * weight no.1 t ≤ no.1.2 :=
      le_trans this hsum
    simp only [(e t).1, (e t).2.1, (e t).2.2] at h2
    have hK : no.1.2 = 0 := rfl
    omega
  have h := hcap 0
  rw [Finset.filter_true_of_mem fun t _ => by simp [hz t, (e t).1]] at h
  revert h
  decide

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ twoProcessorUnitChainsTotalTardinessDec (bitEncode no) = false :=
  ⟨empty_wellFormed _ _ (by decide),
    by simp [twoProcessorUnitChainsTotalTardinessDec, bitDecode_bitEncode, no_infeasible]⟩

/-- A job of weight `2` is malformed, although it is on time at time `0`. -/
example : TwoProcessorUnitChainsTotalTardinessFeasible (([(1, 2, 1)], 0), []) ∧
    ¬ WellFormed (([(1, 2, 1)], 0), []) :=
  ⟨⟨fun _ => 0, running_le _ _ 1 (by decide) (by decide), by unfold Prec; decide, by decide⟩,
    fun h => absurd h.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorUnitChainsTotalTardinessDec [true] = false := by
  have h : bitDecode (α := PrecedenceUnitTaskTardinessInstance) [true] = none := rfl
  simp [twoProcessorUnitChainsTotalTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardiness
