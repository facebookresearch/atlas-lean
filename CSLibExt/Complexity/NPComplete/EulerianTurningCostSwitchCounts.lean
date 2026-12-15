/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingNumbering

/-!
# Counting the ordered switch-network layers

One switch block enumerates every first wire and every different second wire. Each interior
layer retains all but the second switched wire. These exact counts determine the boundaries of
the input, interior, and output vertex blocks.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.OrderedEnumeration

/-- Dropping one position from a full finite interval leaves exactly one fewer position. -/
theorem length_filter_finRange_ne {n : ℕ} (a : Fin n) :
    ((List.finRange n).filter fun b => decide (b ≠ a)).length = n - 1 := by
  let xs := (List.finRange n).filter fun b => decide (b ≠ a)
  have hn : xs.Nodup := (List.nodup_finRange _).filter _
  have he : xs.toFinset = Finset.univ.erase a := by
    ext b
    simp [xs]
  change xs.length = _
  rw [← List.toFinset_card_of_nodup hn, he, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- The switch block has one row for each ordered pair of distinct wires. -/
theorem switchBlock_length (n : ℕ) : (switchBlock n).length = n * (n - 1) := by
  let row (a : Fin n) := ((List.finRange n).filter fun b => decide (a ≠ b)).map (fun b => (a, b))
  have hrow (a : Fin n) : (row a).length = n - 1 := by
    have h : (fun b : Fin n => decide (a ≠ b)) = (fun b => decide (b ≠ a)) := by
      funext b
      simp only [ne_comm]
    simp only [row, h, List.length_map, length_filter_finRange_ne]
  have hsum (xs : List (Fin n)) : (xs.flatMap row).length = xs.length * (n - 1) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.flatMap_cons, List.length_append, hrow, ih, List.length_cons, Nat.succ_mul]
      omega
  change ((List.finRange n).flatMap row).length = _
  rw [hsum, List.length_finRange]

/-- The universal schedule repeats the exact block once per wire. -/
theorem switchSchedule_length (n : ℕ) : (switchSchedule n).length = n * (n * (n - 1)) := by
  simp [switchSchedule, switchBlock_length]

namespace SwitchNetwork

variable {q : ℕ} (S : SwitchNetwork q)

/-- The ordered representatives of the interior vertices of an arbitrary switch network. -/
def orderedLayerVertices : OrderedEnumeration S.LayerVertex :=
  ((fin S.schedule.length).prod (fin q)).filter (fun p => p.2 ≠ (S.schedule.get p.1).2)

private theorem length_filterMap_dite {α : Type*} (xs : List α) (P : α → Prop)
    [DecidablePred P] :
    (xs.filterMap (fun a => if h : P a then some (⟨a, h⟩ : Subtype P) else none)).length =
      (xs.filter fun a => decide (P a)).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : P a <;> simp [h, ih]

/-- There are exactly `q-1` retained vertex labels per switch. -/
theorem orderedLayerVertices_length : S.orderedLayerVertices.entries.length =
    S.schedule.length * (q - 1) := by
  let P (p : Fin S.schedule.length × Fin q) := p.2 ≠ (S.schedule.get p.1).2
  let row (i : Fin S.schedule.length) := (List.finRange q).map (fun j => (i, j))
  change (((List.finRange S.schedule.length).flatMap row).filterMap
    (fun a => if h : P a then some (⟨a, h⟩ : Subtype P) else none)).length = _
  rw [length_filterMap_dite]
  have hrow (i : Fin S.schedule.length) :
      ((row i).filter fun p => decide (P p)).length = q - 1 := by
    unfold row
    rw [List.filter_map, List.length_map]
    change ((List.finRange q).filter fun j => decide (j ≠ (S.schedule.get i).2)).length = q - 1
    exact length_filter_finRange_ne _
  have hlen (xs : List (Fin S.schedule.length)) :
      ((xs.flatMap row).filter fun a => decide (P a)).length = xs.length * (q - 1) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons,
        hrow, ih, Nat.succ_mul]
      omega
  rw [hlen, List.length_finRange]

end SwitchNetwork

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
