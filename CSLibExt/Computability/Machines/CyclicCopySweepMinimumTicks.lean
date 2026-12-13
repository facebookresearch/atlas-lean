/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Parallel ticks in a tagged circular predecessor-copy sweep -/

@[expose] public section
namespace CopyRun
open Finset

/-- **Reset the tick at a fresh predecessor tag; otherwise extend the strict dependence run.**
The ring is opened at a cell reporting the original tag of the last cell.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
addressed tape cells. The sweep labeling is local. Defined here. -/
def early (y : Nat → Nat) : Nat → Nat
  | 0 => 0 | i+1 => if y (i+1)=i then 0 else early y i+1

/-- **The final origin tags specify the time inequalities and the least possible last tick.**
There are $n+1$ cells, initially tagged by address. Every cell copies its cyclic
predecessor once; equal-tick readers see old data. Number the ring from a cell
reporting the last cell's original tag. Every next report is either its immediate
predecessor's original tag or that predecessor's final tag. Under this local test,
the canonical tick labeling is pointwise earliest. The maximum of these labels is
the minimum last tick with clocks starting at zero, including for a constant report.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape locations. The one-sweep origin inverse is local. Proved here. -/
theorem timing (n : Nat) (y : Nat → Nat) (seam : y 0 = n) :
    let ok := fun T : Nat → Nat => y 0=(if T n < T 0 then y n else n) ∧
      ∀ i < n,y (i+1)=(if T i < T (i+1) then y i else i)
    let fits := ∀ i < n,y (i+1)=i ∨ y (i+1)=y i
    ( (∃ T,ok T) ↔ fits ) ∧ (fits →
      (∀ T,ok T ↔ T 0 ≤ T n ∧ ∀ i < n,(T i < T (i+1) ↔ y (i+1)≠i)) ∧
      IsLeast {z | ∃ T,ok T ∧ (range (n+1)).sup T=z} ((range (n+1)).sup (early y))) := by
  intro ok fits
  have bounds (h : fits) i (le : i ≤ n) : y i=n ∨ y i < i := by
    induction i with
    | zero => exact Or.inl seam
    | succ i ih => rcases h i (by omega) with eq|eq
                   · exact Or.inr (by omega)
                   · rw [eq]; rcases ih (by omega) with eq'|lt
                     · exact Or.inl eq'
                     · exact Or.inr (by omega)
  have iff' (h : fits) T : ok T ↔ T 0 ≤ T n ∧ ∀ i < n,(T i < T (i+1) ↔ y (i+1)≠i) := by
    constructor
    · rintro ⟨z,v⟩; have init : T 0 ≤ T n := by
        by_contra! back; have z := z; simp only [back,ite_true,seam] at z
        have all' j (le : j ≤ n) (eq : y j=n) : T 0 ≤ T j := by
          induction j with
          | zero => exact le_rfl
          | succ j ih => have e := v j (by omega); split_ifs at e with rise
                         · exact (ih (by omega) (e ▸ eq)).trans rise.le
                         · omega
        exact back.not_ge (all' n le_rfl z.symm)
      refine ⟨init,?_⟩; intro i hn; have e := v i hn; have b := bounds h i hn.le
      split_ifs at e <;> omega
    · rintro ⟨z,v⟩; refine ⟨by simpa [show ¬ T n < T 0 by omega] using seam,?_⟩
      intro i lt; have e := h i lt; have b := v i lt; split_ifs <;> omega
  have witness (h : fits) : ok (early y) := by
    apply (iff' h _).2; refine ⟨Nat.zero_le _,?_⟩; intro i _; rw [early]; split_ifs <;> omega
  constructor
  · refine ⟨?_,fun h => ⟨_,witness h⟩⟩; rintro ⟨T,_,v⟩ i lt; have e := v i lt
    split_ifs at e <;> tauto
  · intro h; refine ⟨iff' h,⟨⟨_,witness h,rfl⟩,?_⟩⟩; rintro z ⟨T,valid,rfl⟩
    have low i (le : i ≤ n) : early y i ≤ T i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih => have e := ((iff' h T).1 valid).2 i (by omega); rw [early]; split_ifs <;> omega
    apply Finset.sup_le; intro i m
    exact (low _ (by have := mem_range.mp m; omega)).trans (Finset.le_sup (f:=T) m)

end CopyRun
