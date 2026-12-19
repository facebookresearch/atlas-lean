/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Stored charge on repeated tape scans -/

@[expose] public section
namespace LapCharge
open Finset

/-- **A full store gains the scheduled increment, spilling whatever exceeds capacity.**
A negative value denotes a failed scan. The ledger records cumulative signed increments,
so that the increment at tick $t$ is the difference between its next and current values.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressing cells of a tape, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape positions. The resource model is local. Defined here. -/
def level (B : Int) (s : Nat → Int) : Nat → Int
  | 0 => B | t+1 => min B (level B s t+(s (t+1)-s t))

/-- **Infinite operation requires nonnegative lap drift and the largest circular interval deficit.**
The store starts full. It survives exactly when no net loss accumulates per lap and
its capacity covers every decrease from a starting phase to a point at most one lap
later. Thus the largest such decrease is the least capacity if the lap gain is
nonnegative; no finite capacity works otherwise. Intervals of length zero are allowed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressing cells of a tape, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
tape addressing. The resource and circular capacity bound are local. Proved here. -/
theorem capacity (s : Nat → Int) (n : Nat) (g : Int) (pos : 0 < n)
    (lap : ∀ t, s (t + n) = s t + g) :
    let A := (range n) ×ˢ (range (n+1))
    let loss := fun p : Nat × Nat => s p.1-s (p.1+p.2)
    let M := A.sup' (show A.Nonempty from ⟨(0,0),mem_product.mpr
      ⟨mem_range.mpr pos,mem_range.mpr (by omega)⟩⟩) loss
    (∀ B,(∀ t,0 ≤ level B s t) ↔ 0 ≤ g ∧ M ≤ B) ∧
      (0 ≤ g → IsLeast {B | ∀ t,0 ≤ level B s t} M) := by
  intro A loss M
  have bound (B t u) (le : u ≤ t) : level B s t ≤ B+s t-s u := by
    induction t with
    | zero => rw [show u=0 by omega]; simp [level]
    | succ t ih => by_cases eq : u=t+1
                   · subst u; simp [level]
                   · have h := ih (by omega); have q := min_le_right B (level B s t+(s (t+1)-s t))
                     change min _ _ ≤ _; omega
  have tight B t : ∃ u ≤ t,level B s t=B+s t-s u := by
    induction t with
    | zero => exact ⟨0,by omega,by simp [level]⟩
    | succ t ih => obtain ⟨u,ut,eq⟩ := ih; rw [level]
                   by_cases h : B ≤ level B s t+(s (t+1)-s t)
                   · exact ⟨t+1,le_rfl,by rw [min_eq_left h]; ring⟩
                   · exact ⟨u,by omega,by rw [min_eq_right (by omega),eq]; ring⟩
  have repeat' (t a) : s (t+a*n)=s t+(a:Int)*g := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_mul,←Nat.add_assoc,lap,ih]; push_cast; ring
  have iff' B : (∀ t,0 ≤ level B s t) ↔ 0 ≤ g ∧ M ≤ B := by
    constructor
    · intro good; constructor
      · by_contra! bad; have b0 := good 0; change 0 ≤ B at b0
        let a := B.toNat+1; have v := bound B (0+a*n) 0 (by omega); rw [repeat'] at v
        have p := good (0+a*n); have ag : (a:Int)*g ≤ -(a:Int) := by
          have h : g ≤ -1 := by omega
          have := mul_le_mul_of_nonneg_left h (show (0:Int) ≤ a by positivity); linarith
        dsimp only [a] at *; omega
      · apply Finset.sup'_le _ _; rintro ⟨i,k⟩ _; have h := bound B (i+k) i (by omega)
        have t := good (i+k); dsimp [loss]; omega
    · rintro ⟨drift,maxLoss⟩ t; obtain ⟨u,ut,eq⟩ := tight B t
      let d := t-u; let a := u%n; let b := d%n
      have splitU : a+(u/n)*n=u := by dsimp [a]; rw [Nat.mul_comm,Nat.mod_add_div]
      have splitT : a+b+((u/n)+(d/n))*n=t := by
        have sd : b+(d/n)*n=d := by dsimp [b]; rw [Nat.mul_comm,Nat.mod_add_div]
        rw [Nat.add_mul]; omega
      have mem : (a,b) ∈ A := mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ pos),
        mem_range.mpr (by have h := Nat.mod_lt d pos; omega)⟩
      have base := (Finset.le_sup' loss mem).trans maxLoss; dsimp only [loss] at base
      have eu := repeat' a (u/n); rw [splitU] at eu
      have et := repeat' (a+b) (u/n+d/n); rw [splitT] at et
      have nn : 0 ≤ ((d/n:Nat):Int)*g := mul_nonneg (by positivity) drift
      rw [Nat.cast_add,add_mul] at et; linarith
  exact ⟨iff',fun h => ⟨(iff' M).2 ⟨h,le_rfl⟩,fun B m => ((iff' B).1 m).2⟩⟩

end LapCharge
