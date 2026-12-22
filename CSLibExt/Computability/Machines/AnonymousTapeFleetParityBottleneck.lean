/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! # Anonymous tape-head snapshots with a fixed clock parity -/

@[expose] public section
namespace FleetClock
open Finset

/-- **A head moves by exactly one tape cell per tick.**
Intermediate collisions with other heads are allowed and do not identify trajectories.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.6, machines with several tape heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
multihead motion. The no-idle reachability relation is local. Defined here. -/
inductive Travels : Nat → Int → Int → Prop
  | start (x) : Travels 0 x x
  | left {t x y} : Travels t x y → Travels (t+1) x (y-1)
  | right {t x y} : Travels t x y → Travels (t+1) x (y+1)

private theorem single (t : Nat) (x y : Int) : Travels t x y ↔
    |x-y| ≤ (t:Int) ∧ (y-x)%2=(t:Int)%2 := by
  induction t generalizing x y with
  | zero => constructor
            · intro h; cases h; simp
            · rintro ⟨cap,_⟩; have eq : x=y := by simpa [abs_nonpos_iff,sub_eq_zero] using cap
              exact eq ▸ Travels.start x
  | succ t ih => constructor
                 · intro h; cases h with
                   | left h => obtain ⟨c,p⟩ := (ih ..).1 h; rw [abs_le] at c ⊢; omega
                   | right h => obtain ⟨c,p⟩ := (ih ..).1 h; rw [abs_le] at c ⊢; omega
                 · rintro ⟨cap,par⟩; rw [abs_le] at cap
                   by_cases le : x≤y
                   · have h := (ih x (y-1)).2 ⟨abs_le.mpr (by omega),by omega⟩
                     simpa using Travels.right h
                   · have h := (ih x (y+1)).2 ⟨abs_le.mpr (by omega),by omega⟩
                     simpa using Travels.left h

/-- **Sorting within each compatible parity lane gives the sharp fleet bottleneck.**
In one lane the source addresses share a parity and every destination has the parity
required by the chosen clock. Arrays are in nondecreasing order, allowing ties. Any
successful matching forces the rank-matched displacements to fit, and matching equal
ranks attains their maximum. Thus for any clock of that parity the maximum is the
only additional constraint. Apply the same criterion to both parity lanes, which do
not exchange heads at this clock parity.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.6, machines with several tape heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
simultaneous heads. The sorted feasibility threshold is local. Proved here. -/
theorem threshold {n : Nat} (x y : Fin n → Int) (sx : Monotone x) (sy : Monotone y)
    (p : Nat) (phase : ∀ i j, (y j - x i) % 2 = (p : Int) % 2) :
    let B := (univ : Finset (Fin n)).sup (fun i => |x i-y i|.toNat)
    (∀ t : Nat,(t:Int)%2=(p:Int)%2 →
      ((∃ f : Equiv.Perm (Fin n),∀ i,Travels t (x i) (y (f i))) ↔ B ≤ t)) ∧
      (0<n → (B:Int)%2=(p:Int)%2) := by
  classical
  intro B
  have quant (f : Equiv.Perm (Fin n)) (a b : Fin n → Int) (ma : Monotone a) (mb : Monotone b)
      (t : Nat) (h : ∀ i,a i ≤ b (f i)+t) (j : Fin n) : a j ≤ b j+t := by
    by_contra! bad
    have maps : Set.MapsTo f.symm ↑(Iic j) ↑(Iio j) := by
      intro i im; apply mem_Iio.mpr; by_contra! le
      have u := h (f.symm i); rw [f.apply_symm_apply] at u
      have l := ma le; have r := mb (mem_Iic.mp im); omega
    have count := card_le_card_of_injOn f.symm maps f.symm.injective.injOn
    rw [Fin.card_Iic,Fin.card_Iio] at count; omega
  refine ⟨?_,?_⟩
  · intro t par; constructor
    · rintro ⟨f,go⟩; apply Finset.sup_le; intro i _
      have l := quant f x y sx sy t (fun j => by
        have h := ((single ..).1 (go j)).1; rw [abs_le] at h; omega) i
      have r := quant f.symm y x sy sx t (fun j => by
        have h := ((single ..).1 (go (f.symm j))).1; rw [abs_le,f.apply_symm_apply] at h; omega) i
      have c : |x i-y i| ≤ (t:Int) := abs_le.mpr (by omega); omega
    · intro cap; refine ⟨Equiv.refl _,?_⟩; intro i; apply (single ..).2
      have h := (le_sup (f:=fun j => |x j-y j|.toNat) (mem_univ i)).trans cap
      change |x i-y i| ≤ (t:Int) ∧ _
      exact ⟨by omega,(phase i i).trans par.symm⟩
  · intro ne; obtain ⟨i,im,mx⟩ := exists_max_image (univ : Finset (Fin n))
      (fun j => |x j-y j|.toNat) ⟨⟨0,ne⟩,mem_univ _⟩
    have eq : B=|x i-y i|.toNat :=
      le_antisymm (Finset.sup_le mx) (le_sup (f:=fun j => |x j-y j|.toNat) im)
    rw [eq,Int.toNat_of_nonneg (abs_nonneg _)]; have h := phase i i
    rcases le_total (x i) (y i) with le|le <;> simp [abs_of_nonpos,abs_of_nonneg,le] <;> omega

end FleetClock
