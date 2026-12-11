/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver

/-!
# Printing a block of ones
-/

@[expose] public section

namespace Cslib.BusyBeaverWanted

open Cslib.BusyBeaver

-- Blank cells extend the block to the right; the last write turns the head back into it.
private def printer (x : ℕ) : Machine (x + 1) := fun q s =>
  if s = 1 then (1, .right, none)
  else if h : q.val < x then (1, .right, some ⟨q.val + 1, by omega⟩)
  else (1, .left, some 0)

private def strip (t : ℕ) (i : ℤ) : Fin 2 := if 0 ≤ i ∧ i < (t : ℤ) then 1 else 0

private theorem extend_strip (t : ℕ) : Function.update (strip t) (t : ℤ) 1 = strip (t + 1) := by
  funext i
  by_cases h : i = (t : ℤ)
  · subst i; simp [strip]
  · rw [Function.update_of_ne h]
    have same : (0 ≤ i ∧ i < (t : ℤ)) ↔ (0 ≤ i ∧ i < ((t + 1 : ℕ) : ℤ)) := by omega
    simp only [strip, same]

private theorem run_printer (x t : ℕ) (ht : t ≤ x) :
    run (printer x) t = ⟨some ⟨t, by omega⟩, t, strip t⟩ := by
  induction t with
  | zero =>
    simp [run_zero, initial, initialState, show (fun i : ℤ => (0 : Fin 2)) = strip 0 by
      funext i; simp [strip, show ¬ (0 ≤ i ∧ i < 0) by omega]]
  | succ t ih =>
    rw [run_succ, ih (by omega)]
    have h : t < x := by omega
    have blank : strip t t = 0 := by simp [strip]
    simp [step, blank, printer, h, Move.shift, extend_strip]

private theorem run_turn (x : ℕ) :
    run (printer x) (x + 1) = ⟨some 0, (x : ℤ) - 1, strip (x + 1)⟩ := by
  rw [run_succ, run_printer x x le_rfl]
  have blank : strip x x = 0 := by simp [strip]
  simp [step, blank, printer, Move.shift, extend_strip, sub_eq_add_neg]

private theorem run_stop (x : ℕ) (hx : 1 ≤ x) :
    run (printer x) (x + 2) = ⟨none, x, strip (x + 1)⟩ := by
  rw [show x + 2 = (x + 1)+1 from rfl, run_succ, run_turn]
  have one : strip (x + 1) ((x : ℤ) - 1) = 1 := by simp [strip, show x ≠ 0 by omega]
  have upd : Function.update (strip (x + 1)) ((x : ℤ) - 1) 1 = strip (x + 1) := by
    rw [← one, Function.update_eq_self]
  simp [step, printer, one, upd, Move.shift]

/-- **A block of ones on the blank tape.** For every integer $x \ge 1$, some Busy Beaver machine
with $x+1$ working states halts on the blank tape with exactly $x+1$ ones. They form a single
block, and the head stops on its rightmost cell.

Source: T. Radó, On non-computable functions, Bell System Technical Journal 41(3) (1962).
P. Michel, *The Busy Beaver Competition: a historical survey*, v7 (30 November 2022), §2, p. 4,
<https://arxiv.org/pdf/0906.3749v7>, defines the blank-tape score by counting nonblank cells at
halt. The construction of an $(x+1)$-state printer for $x\ge1$ that leaves exactly $x+1$
consecutive ones and halts on the rightmost one is proved here. -/
theorem exists_block_of_ones_wanted (x : ℕ) (hx : 1 ≤ x) :
    ∃ (M : Machine (x + 1)) (h : Halts M),
      onesAt M (haltTime M h) = x + 1 ∧
      ∀ i : ℤ, (run M (haltTime M h)).tape i = 1 ↔
        i ∈ Set.Icc ((run M (haltTime M h)).head - (x : ℤ))
          (run M (haltTime M h)).head := by
  have stop : HaltsWithin (printer x) (x + 2) := congrArg Config.state (run_stop x hx)
  let h : Halts (printer x) := ⟨x + 2, stop⟩
  have time : haltTime (printer x) h = x + 2 := by
    apply le_antisymm (haltTime_le _ _ stop)
    have halted : (run (printer x) (haltTime _ h)).state = none := haltsWithin_haltTime _ h
    by_contra! ht
    rcases le_or_gt (haltTime (printer x) h) x with hle | hgt
    · rw [run_printer x _ hle] at halted
      contradiction
    · rw [show haltTime (printer x) h = x + 1 by omega, run_turn] at halted
      contradiction
  refine ⟨printer x, h, ?_⟩
  rw [time]
  have tape (i : ℤ) : strip (x + 1) i = 1 ↔ 0 ≤ i ∧ i ≤ (x : ℤ) := by
    simp [strip]
  constructor
  · unfold onesAt
    rw [run_stop x hx]
    have cells : ((Finset.Icc (-((x + 2 : ℕ) : ℤ)) ((x + 2 : ℕ) : ℤ)).filter
        (fun i => strip (x + 1) i = 1)) = Finset.Icc 0 (x : ℤ) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, tape]
      omega
    rw [cells, Int.card_Icc]
    omega
  · intro i
    simpa only [run_stop x hx, sub_self, Set.mem_Icc] using tape i

end Cslib.BusyBeaverWanted
