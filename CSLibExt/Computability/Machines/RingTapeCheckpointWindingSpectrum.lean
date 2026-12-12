/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! # Winding information in a checkpointed ring walk -/

@[expose] public section
namespace RingWind
open Finset

/-- **A block travels its number of right steps minus its number of left steps.**
Every tick makes one move. The displacement is recorded before reduction modulo the
ring size, so paths that wind around the ring can differ by whole multiples of it.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, unit tape-head moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives unit
head moves. The ring is local. Defined here. -/
def travel : List Bool → Int
  | [] => 0 | b::w => (if b then 1 else -1)+travel w

/-- **A checkpoint gap admits exactly the windings lifting its chosen representative displacement.**
A gap contains its number of ticks and an integer representative of the observed
change in residue. A lift with winding $z$ travels that change plus $mz$ cells.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, unit tape-head moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
timed positions. The modular observation is local. Defined here. -/
def Fits (m : Nat) (g : Nat × Int) (z : Int) :=
  ∃ w : List Bool,w.length=g.1 ∧ travel w=g.2+(m:Int)*z

/-- **A trace adds winding increments over successive checkpoint gaps.**
Empty schedules have zero total relative winding. Changing the chosen representatives
translates the winding coordinate; the physical displacements remain unchanged.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, unit tape-head moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
blocks of head motion. Defined here. -/
inductive Total (m : Nat) : List (Nat × Int) → Int → Prop where
  | nil : Total m [] 0
  | cons {g gs x y} : Fits m g x → Total m gs y → Total m (g::gs) (x+y)

/-- **All feasible total winding increments form one gap-free arithmetic interval.**
For an even ring the increment step is one and for an odd ring it is two. The
single-gap test uses the lifted distance bound and the exact parity of the clock.
If every gap is feasible there is an attained least winding and a finite width;
every increment in steps of the indicated size up through that width is realized.
One infeasible gap instead excludes every total.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, unit tape-head moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
head speed. The winding spectrum is local. Proved here. -/
theorem spectrum (m : Nat) (positive : 0 < m) (gs : List (Nat × Int)) :
    let step : Int := if m%2=0 then 1 else 2
    (∀ g z,Fits m g z ↔ let d := g.2+(m:Int)*z;
      -(g.1:Int) ≤ d ∧ d ≤ g.1 ∧ d%2=(g.1:Int)%2) ∧
    (((∀ g ∈ gs,∃ z,Fits m g z) ↔ ∃ x,Total m gs x) ∧
      ((∀ g ∈ gs,∃ z,Fits m g z) → ∃ a : Int,∃ w : Nat,∀ z,
        Total m gs z ↔ ∃ j ≤ w,z=a+step*j)) := by
  classical
  intro step
  have blocks (n : Nat) (d : Int) : (∃ w : List Bool,w.length=n ∧ travel w=d) ↔
      -(n:Int) ≤ d ∧ d ≤ n ∧ d%2=(n:Int)%2 := by
    induction n generalizing d with
    | zero => simp [travel]; omega
    | succ n ih =>
      constructor
      · rintro ⟨w,len,e⟩; cases w with
        | nil => simp at len
        | cons b w => have lim := (ih (travel w)).1 ⟨w,by simpa using len,rfl⟩
                      cases b <;> simp [travel] at e <;> omega
      · intro h; by_cases left : d ≤ n
        · obtain ⟨w,l,t⟩ := (ih (d+1)).2 (by omega)
          exact ⟨false::w,by simp [l],by simp [travel,t]⟩
        · obtain ⟨w,l,t⟩ := (ih (d-1)).2 (by omega)
          exact ⟨true::w,by simp [l],by simp [travel,t]⟩
  have check (g : Nat × Int) (z) := blocks g.1 (g.2+(m:Int)*z)
  have gap (g : Nat × Int) (feasible : ∃ z,Fits m g z) : ∃ a : Int,∃ w : Nat,∀ z,
      Fits m g z ↔ ∃ j ≤ w,z=a+step*j := by
    let S := (Icc (-((g.1:Int)+|g.2|)) ((g.1:Int)+|g.2|)).filter (Fits m g)
    have mem (z) : z ∈ S ↔ Fits m g z := by
      simp only [S,mem_filter,mem_Icc,and_iff_right_iff_imp]; intro f; have h := (check g z).1 f
      have b := abs_le.mp (le_refl |g.2|); have p : 1 ≤ (m:Int) := by exact_mod_cast positive
      by_cases sg : 0 ≤ z
      · have le := mul_le_mul_of_nonneg_right p sg; simp at le; omega
      · have le := mul_le_mul_of_nonpos_right p (by omega : z ≤ 0); simp at le; omega
    obtain ⟨z0,f0⟩ := feasible; have non : S.Nonempty := ⟨z0,(mem _).2 f0⟩
    let a := S.min' non; let b := S.max' non
    have am : a ∈ S := min'_mem ..; have bm : b ∈ S := max'_mem ..
    have af := (check g a).1 ((mem a).1 am); have bf := (check g b).1 ((mem b).1 bm)
    have sp : 0 < step := by dsimp [step]; split_ifs <;> omega
    have modlaw (z : Int) : (g.2+(m:Int)*z)%2=(g.1:Int)%2 ↔ (z-a)%step=0 := by
      have mod := af.2.2; rw [Int.add_emod,Int.mul_emod] at mod ⊢
      dsimp only [step]; split_ifs with e
      · have eq : (m:Int)%2=0 := by exact_mod_cast e
        have rest : g.2%2=(g.1:Int)%2 := by simpa [eq] using mod
        simp [eq,rest]
      · have eq : (m:Int)%2=1 := by
          have other : m%2=1 := by omega
          exact_mod_cast other
        simp [eq] at mod ⊢; omega
    have bw := (modlaw b).1 bf.2.2; have ba : a ≤ b := min'_le S b bm
    refine ⟨a,((b-a)/step).toNat,?_⟩; intro z; constructor
    · intro fit; have mz := (mem z).2 fit; have lo := min'_le S z mz; have hi := le_max' S z mz
      have div := (modlaw z).1 ((check g z).1 fit).2.2
      refine ⟨((z-a)/step).toNat,?_,?_⟩ <;> dsimp only [step] at * <;> split_ifs at * <;> omega
    · rintro ⟨j,lim,rfl⟩; have hi : a+step*j ≤ b := by
                              dsimp only [step] at *; split_ifs at * <;> omega
      have lo : a ≤ a+step*j := by nlinarith
      apply (check ..).2; refine ⟨?_,?_,(modlaw _).2 ?_⟩
      · linarith [mul_le_mul_of_nonneg_left lo (show 0 ≤ (m:Int) by positivity),af.1]
      · linarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ (m:Int) by positivity),bf.2.1]
      · simp
  have fromTotal {xs t} (h : Total m xs t) : ∀ g ∈ xs,∃ z,Fits m g z := by
    induction h with
    | nil => simp
    | cons hd _ ih => intro g mem'; rcases List.mem_cons.mp mem' with rfl|mem'
                      · exact ⟨_,hd⟩
                      · exact ih _ mem'
  have combine (xs : List (Nat × Int)) (ok : ∀ g ∈ xs,∃ z,Fits m g z) :
      ∃ a : Int,∃ w : Nat,∀ z,Total m xs z ↔ ∃ j ≤ w,z=a+step*j := by
    induction xs with
    | nil => exact ⟨0,0,fun z => by constructor
                                    · intro h; cases h; exact ⟨0,le_rfl,by simp⟩
                                    · rintro ⟨j,b,rfl⟩
                                      have e : j=0 := by omega
                                      simpa only [e,Nat.cast_zero,mul_zero,zero_add] using
                                        (Total.nil (m:=m))⟩
    | cons g xs ih =>
      obtain ⟨a,r,head⟩ := gap g (ok _ (by simp))
      obtain ⟨b,s,rest⟩ := ih (fun x h => ok _ (by simp [h]))
      refine ⟨a+b,r+s,?_⟩; intro z; constructor
      · intro h; cases h with | cons f t =>
          obtain ⟨j,jr,rfl⟩ := (head _).1 f; obtain ⟨k,ks,rfl⟩ := (rest _).1 t
          exact ⟨j+k,by omega,by push_cast; ring⟩
      · rintro ⟨j,lim,rfl⟩; let u := min r j; let v := j-u
        have uv : u+v=j := by dsimp [u,v]; omega
        have e : (a+step*u)+(b+step*v)=a+b+step*j := by rw [←uv]; push_cast; ring
        rw [←e]; exact .cons ((head _).2 ⟨u,min_le_left ..,rfl⟩)
          ((rest _).2 ⟨v,by dsimp [v,u]; omega,rfl⟩)
  refine ⟨check,⟨?_,fun ⟨_,h⟩ => fromTotal h⟩,combine gs⟩
  intro ok; obtain ⟨a,w,h⟩ := combine gs ok; exact ⟨a,(h a).2 ⟨0,Nat.zero_le _,by simp⟩⟩

end RingWind
