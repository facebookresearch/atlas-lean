/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.TopToRandom

open MeasureTheory ProbabilityTheory.TopToRandom Equiv
open scoped ENNReal

-- Putting the top card in the bottom slot must shift the other cards towards the top.
example : List.ofFn (deck (Equiv.refl (Fin 3)) 1 (fun _ ↦ 2)) = [1, 2, 0] := by decide

-- The singleton deck is already at the top at time zero, but its reinsertion is at time one.
example (j : ℕ → Fin 1) : reinsertionTime (Equiv.refl (Fin 1)) j = 1 := by
  let d := Equiv.refl (Fin 1)
  have h := hittingAfter_le_of_mem (u := fun t w ↦ deck d t w 0)
    (s := {d (Fin.last 0)}) (ω := j) (le_refl (0 : ℕ)) (by rfl)
  have he : hittingAfter (fun t w ↦ deck d t w 0) {d (Fin.last 0)} 0 j = 0 :=
    le_antisymm h bot_le
  change hittingAfter (fun t w ↦ deck d t w 0) {d (Fin.last 0)} 0 j + 1 = 1
  rw [he, zero_add]

-- On the null path that always puts the top card back on top, the time remains infinite.
example : reinsertionTime (Equiv.refl (Fin 2)) (fun _ ↦ 0) = ⊤ := by
  let d := Equiv.refl (Fin 2)
  have h (t : ℕ) : deck d t (fun _ ↦ 0) = d := by
    induction t with
    | zero => rfl
    | succ t ih => simp only [deck, ih, Fin.cycleRange_zero]; rfl
  have he := (hittingAfter_eq_top_iff (u := fun t w ↦ deck d t w 0) (s := {d (Fin.last 1)})
    (n := 0) (ω := fun _ ↦ 0)).2 (fun t _ ↦ by rw [h]; decide)
  change hittingAfter _ _ 0 _ + 1 = ⊤
  rw [he]; rfl

-- With the original bottom card on top, either of the other positions is equally likely
-- to hold card zero. No assumption that the entire deck is already uniform is needed.
example (t : ℕ) : let X := deck (Equiv.refl (Fin 3)) t
    shuffleLaw 2 {j | X j 0 = 2 ∧ X j 1 = 0} =
      shuffleLaw 2 {j | X j 0 = 2 ∧ X j 2 = 0} := by
  let S : Set (Fin 3) := {2}ᶜ
  have hs (e : Perm (Fin 3)) (he : e 0 = 2) : e '' Set.Ioi 0 = S := by
    rw [Equiv.image_eq_preimage_symm]
    ext c
    change 0 < e.symm c ↔ c ≠ 2
    rw [← he, Fin.pos_iff_ne_zero]
    exact e.symm_apply_eq.not
  have erase (e : Perm (Fin 3)) (Q : Prop) :
      (e 0 = 2 ∧ e '' Set.Ioi 0 = S ∧ Q) ↔ e 0 = 2 ∧ Q := by
    by_cases he : e 0 = 2 <;> simp_all
  have h := uniform_below_bottom (Equiv.refl (Fin 3)) t 0 S (Equiv.swap 1 2)
    (by intro i hi; have : i = 0 := le_antisymm hi (Fin.zero_le _); subst i; decide)
    {e | e 1 = 0}
  simpa only [Equiv.refl_apply, show Fin.last 2 = 2 from rfl, Set.mem_ofPred_eq,
    Equiv.trans_apply, Equiv.swap_apply_left, erase] using h

-- Strong stationarity checks both the marginal and its factorization on a time fiber.
example (d e : Perm (Fin 3)) :
    shuffleLaw 2 {j | deck d ((reinsertionTime d j).untopD 0) j = e} = 1 / 6 ∧
    shuffleLaw 2 {j | reinsertionTime d j = 4 ∧ deck d 4 j = e} =
      shuffleLaw 2 {j | reinsertionTime d j = 4} / 6 := by
  have h := (uniform_at_reinsertion d).2 e
  norm_num [Nat.factorial] at h
  constructor
  · simpa only [one_div] using h.1
  · exact h.2 4
