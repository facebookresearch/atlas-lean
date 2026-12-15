/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSwitchNetwork

/-!
# Forward permutations of the apex switch layers

Each layer can act as the identity or as its scheduled transposition. A wire enters the first
layer first, so the forward composition is the inverse of the list-order product of the chosen
transpositions. The repeated switch schedule can therefore realize every forward permutation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

namespace SwitchNetwork

variable {n : ℕ}

/-- Apply a particular scheduled transposition when selected, and the identity otherwise. -/
def switchPerm (wires : Fin n × Fin n) (selectSwitch : Bool) : Equiv.Perm (Fin n) :=
  if selectSwitch then Equiv.swap wires.1 wires.2 else 1

/-- The permutation after passing the first `k` layers, taking the layers in forward order.
If `k` exceeds the schedule length this acts on every layer. -/
def forwardThrough : (schedule : List (Fin n × Fin n)) →
    (Fin schedule.length → Bool) → ℕ → Equiv.Perm (Fin n)
  | _, _, 0 => 1
  | [], _, _ + 1 => 1
  | pair :: rest, selectSwitch, k + 1 =>
    forwardThrough rest (fun j => selectSwitch j.succ) k * switchPerm pair (selectSwitch 0)

/-- The forward permutation at the next gap is obtained by first reaching the current gap and
then applying this gap's next switch. -/
theorem forwardThrough_succ (schedule : List (Fin n × Fin n))
    (selectSwitch : Fin schedule.length → Bool) (i : Fin schedule.length) :
    forwardThrough schedule selectSwitch (i.val + 1) =
      switchPerm (schedule.get i) (selectSwitch i) *
        forwardThrough schedule selectSwitch i.val := by
  induction schedule with
  | nil => exact i.elim0
  | cons pair rest ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [forwardThrough]
    · change forwardThrough rest (fun k => selectSwitch k.succ) (j.val + 1) *
        switchPerm pair (selectSwitch 0) = switchPerm (rest.get j) (selectSwitch j.succ) *
        (forwardThrough rest (fun k => selectSwitch k.succ) j.val *
          switchPerm pair (selectSwitch 0))
      rw [ih (fun k => selectSwitch k.succ) j, mul_assoc]

private theorem exists_switchSelection_of_sublist {moves schedule : List (Fin n × Fin n)}
    (h : moves.Sublist schedule) :
    ∃ selected : Fin schedule.length → Bool,
      forwardThrough schedule selected schedule.length =
        ((moves.map fun p => Equiv.swap p.1 p.2).prod)⁻¹ := by
  induction h with
  | slnil => exact ⟨fun i => i.elim0, by simp [forwardThrough]⟩
  | cons pair _ ih =>
    obtain ⟨selected, h⟩ := ih
    exact ⟨Fin.cases false selected, by simpa [forwardThrough, switchPerm] using h⟩
  | cons_cons pair _ ih =>
    obtain ⟨selected, h⟩ := ih
    have hswap : (Equiv.swap pair.1 pair.2)⁻¹ = Equiv.swap pair.1 pair.2 :=
      Equiv.symm_swap _ _
    refine ⟨Fin.cases true selected, ?_⟩
    simp [forwardThrough, switchPerm, h, mul_inv_rev, hswap]

/-- The universal switch network realizes every permutation of its wire positions when read
from its inputs to its outputs. -/
theorem universal_forwardThrough (σ : Equiv.Perm (Fin n)) :
    ∃ selected : Fin (switchSchedule n).length → Bool,
      forwardThrough (switchSchedule n) selected (switchSchedule n).length = σ := by
  obtain ⟨moves, hsub, hprod⟩ := exists_swap_sublist_switchSchedule σ⁻¹
  obtain ⟨selected, h⟩ := exists_switchSelection_of_sublist hsub
  exact ⟨selected, by rwa [hprod, inv_inv] at h⟩

variable (S : SwitchNetwork n)

/-- A layer permutation does not move a wire to a different representative at that layer. -/
theorem representative_switchPerm (k : Fin S.schedule.length) (active : Bool) (i : Fin n) :
    S.representative k (switchPerm (S.schedule.get k) active i) = S.representative k i := by
  cases active
  · rfl
  · let pair := S.schedule.get k
    change S.representative k (Equiv.swap pair.1 pair.2 i) = S.representative k i
    have hne : pair.1 ≠ pair.2 := S.distinct _ (List.get_mem S.schedule k)
    by_cases hfirst : i = pair.1
    · rw [hfirst, Equiv.swap_apply_left]
      change (if pair.2 = pair.2 then pair.1 else pair.2) =
        if pair.1 = pair.2 then pair.1 else pair.1
      rw [ite_eq_left rfl, ite_eq_right hne]
    by_cases hsecond : i = pair.2
    · rw [hsecond, Equiv.swap_apply_right]
      change (if pair.1 = pair.2 then pair.1 else pair.1) =
        if pair.2 = pair.2 then pair.1 else pair.2
      rw [ite_eq_left rfl, ite_eq_right hne]
    · rw [Equiv.swap_apply_of_ne_of_ne hfirst hsecond]

/-- Both segments used by a selected switch turn are incident to the same layer vertex. -/
theorem switchTurn_inc (k : Fin S.schedule.length) (active : Bool) (i : Fin n) :
    S.graph.Inc (S.layer k i) (k.castSucc, i) ∧
      S.graph.Inc (S.layer k i) (k.succ, switchPerm (S.schedule.get k) active i) := by
  refine ⟨(S.graph_inc_layer_iff k i _).mpr ⟨Or.inl rfl, rfl⟩, ?_⟩
  exact (S.graph_inc_layer_iff k i _).mpr ⟨Or.inr rfl, S.representative_switchPerm k active i⟩

end SwitchNetwork

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
