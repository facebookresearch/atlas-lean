/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.DeletionPotential
import Mathlib.Tactic

open MathlibExt.GameTheory PotentialGame DeletionPotential

namespace MathlibExtTest.GameTheory.DeletionPotential

private abbrev Actions : Bool → Type
  | false => Fin 3
  | true => Bool

private instance (i : Bool) : Nonempty (Actions i) := by
  cases i <;> simp [Actions] <;> infer_instance
private def bit (s : (i : Bool) → Actions i) : ℝ := if (s true : Bool) then 1 else 0
private def num (s : (i : Bool) → Actions i) : ℝ := (s false : Fin 3).val
private def phi (s : (i : Bool) → Actions i) : ℝ := num s + 2 * bit s
private def payoff (i : Bool) (s : (j : Bool) → Actions j) : ℝ :=
  if i then 2 * bit s - num s else num s + bit s

private theorem exact_game : IsExactPotential payoff phi := by
  intro s i a; cases i <;> simp [payoff, phi, bit, num]

private def profile : (j : Bool) → Actions j
  | false => (2 : Fin 3)
  | true => false

-- Deleting the Boolean player leaves a three-action opponent, and conversely. The two
-- restrictions of this same profile have different values in the unique extension.
example : ∃! D, ExtendsByDeletion payoff phi D := (exact_iff_unique_extension ..).mp exact_game

example (D) (hd : ExtendsByDeletion payoff phi D) : D true (omitPlayer profile true) = 4 ∧
    D false (omitPlayer profile false) = 0 := by
  have h := hd profile true; have h' := hd profile false
  norm_num [profile, payoff, bit, num, phi] at h h'; constructor <;> linarith

-- A single player with no possible move leaves a valid empty opponent tuple, unconstrained by
-- any full-profile equation. An extension exists, but cannot be unique.
example (u : Unit → (Unit → Empty) → ℝ) (F : (Unit → Empty) → ℝ) :
    (∃ D, ExtendsByDeletion u F D) ∧ ¬ ∃! D, ExtendsByDeletion u F D := by
  refine ⟨(exact_iff_extension u F).mp (fun s => (s ()).elim), fun h => ?_⟩
  obtain ⟨a⟩ := ((unique_extension_iff u F).mp h).2 ()
    ⟨fun j => (j.property (Subsingleton.elim ..)).elim⟩
  exact a.elim

-- Payoffs do not depend on any actions, so each population admits a constant exact potential.
-- Nevertheless, the two entry orders give different sums: only the second player receives a
-- unit reward, and only if the first has already arrived.
private def bonus (C : Finset Bool) (_ : C → Unit) (i : C) : ℝ :=
  if i.val = true ∧ false ∈ C then 1 else 0

example (C : Finset Bool) : IsExactPotential (fun i s => bonus C s i) (fun _ => 0) := by
  intro s i a; simp [bonus]

example : let s : Bool → Unit := fun _ => ()
    entryTotal bonus s [true, false] = 1 ∧ entryTotal bonus s [false, true] = 0 ∧
    ¬ ∃! V : Finset Bool → ℝ, V ∅ = 0 ∧ ∀ (B : Finset Bool) i, i ∉ B →
      V (insert i B) = V B + entryCharge bonus s B i := by
  intro s
  have h₁ : entryTotal bonus s [true, false] = 1 := by norm_num [entryTotal, entryCharge, bonus]
  have h₂ : entryTotal bonus s [false, true] = 0 := by norm_num [entryTotal, entryCharge, bonus]
  refine ⟨h₁, h₂, fun h => ?_⟩
  have he := (unique_population_iff_order bonus s).mp h _ _
    (by decide) (List.Perm.swap false true [])
  rw [h₁, h₂] at he; norm_num at he

-- At the opposite extreme, charging a player solely for its chosen action satisfies every
-- two-entrant square, and hence yields a unique normalized value even for an infinite label set.
example (s : ℕ → ℝ) :
    let u := fun (B : Finset ℕ) (t : B → ℝ) (i : B) => t i
    ∃! V : Finset ℕ → ℝ, V ∅ = 0 ∧ ∀ (B : Finset ℕ) (i : ℕ), i ∉ B →
      V (insert i B) = V B + entryCharge u s B i := by
  intro u; apply (unique_population_iff_order u s).mpr; apply (entry_order_iff u s).mpr
  intro B i j _ _ _; change s i + s j = s j + s i; exact add_comm ..

#print axioms MathlibExt.GameTheory.DeletionPotential.exact_iff_extension
#print axioms MathlibExt.GameTheory.DeletionPotential.unique_extension_iff
#print axioms MathlibExt.GameTheory.DeletionPotential.entry_order_iff
#print axioms MathlibExt.GameTheory.DeletionPotential.unique_population_iff_order

end MathlibExtTest.GameTheory.DeletionPotential
