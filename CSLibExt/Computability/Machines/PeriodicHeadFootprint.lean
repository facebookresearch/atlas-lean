/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-! # Space footprint of a repeated unit head-motion block -/

@[expose] public section
namespace HeadFootprint

/-- **Record all visited addresses, including the initial address.**
The two Boolean commands displace the head by plus or minus one on a two-sided tape.
There are no skips over cells and no test of a tape symbol in this fixed motion word.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head movement; §6.4, tape variants, pp. 3–4 and 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
position projection of the source's head motions. -/
def visits (x : Int) : List Bool → List Int
  | [] => [x] | b::w => x::visits (x+(if b then 1 else -1)) w

/-- **Summarize one block by displacement and the two extreme relative addresses.**
The second and third entries include the start at zero. Prepending a move translates
the tail summary and adjoins the initial address to the visited interval.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head movement; §6.4, tape variants, pp. 3–4 and 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This summary uses
the two-sided tape convention for the motion projection. -/
def hull : List Bool → Int × Int × Int
  | [] => (0,0,0)
  | b::s => let d : Int := if b then 1 else -1
            let (v,l,h) := hull s; (d+v,min 0 (d+l),max 0 (d+h))

/-- **The displacement component is the final address relative to the starting address.**
The visited-address list is never empty, since it starts with the starting location. Its
last element does not depend on the default supplied to the list accessor.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head movement; §6.4, tape variants, pp. 3–4 and 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This identifies the
summary's displacement with the actual fixed motion. -/
theorem terminal (w : List Bool) (x fallback : Int) :
    (visits x w).getLastD fallback=x+(hull w).1 := by
  induction w generalizing x fallback with
  | nil => simp [visits,hull]
  | cons b w ih =>
    have nonempty (j : Int) : visits j w≠[] := by cases w <;> simp [visits]
    have strip (u : List Int) (ne : u≠[]) : (x::u).getLastD fallback=u.getLastD fallback := by
      cases u with | nil => contradiction | cons a u => rfl
    simp only [visits,strip _ (nonempty _),ih,hull,add_assoc]

/-- **Repeating a block translates its visited interval by the block displacement each time.**
Every cell between the reported extrema is actually visited. If a nonempty sequence of
$n+1$ copies is executed, its lower endpoint is the one-block minimum plus $n$ negative
drift contributions, and similarly for its maximum with positive drift. In particular,
its span increases by exactly $n$ times the absolute net displacement. This includes an
empty motion word or a zero-drift block.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head movement; §6.4, tape variants, pp. 3–4 and 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The textbook
supplies unit head steps. The exact excursion interval and its iteration law are proved here
for fixed traces, not arbitrary machine loops. -/
theorem repeatBlock (w : List Bool) (n : Nat) :
    let (d,l,h) := hull w
    let (v,a,b) := hull (List.replicate (n+1) w).flatten
    (∀ (x i : Int), i ∈ visits x w ↔ x + l ≤ i ∧ i ≤ x + h) ∧
      v=(n+1:Nat)*d ∧ a=l+n*min 0 d ∧ b=h+n*max 0 d ∧ b-a=h-l+n*abs d := by
  have cap (u : List Bool) : (hull u).2.1≤0 ∧ 0≤(hull u).2.2 ∧
      (hull u).2.1≤(hull u).1 ∧ (hull u).1≤(hull u).2.2 := by
    induction u with
    | nil => decide
    | cons c u ih => cases e : hull u with | mk v ab =>
        obtain ⟨a,b⟩ := ab; simp only [e] at ih; cases c <;> simp [hull,e] <;> omega
  have cover (u : List Bool) (x i : Int) :
      i ∈ visits x u ↔ x + (hull u).2.1 ≤ i ∧ i ≤ x + (hull u).2.2 := by
    induction u generalizing x with
    | nil => simp [visits,hull]; omega
    | cons c u ih =>
      rcases e : hull u with ⟨v,a,b⟩; have bounds := cap u; simp only [e] at bounds
      cases c <;> simp [hull,e,visits,ih] <;> omega
  have cat (u v : List Bool) : hull (u++v)=
      ((hull u).1+(hull v).1,min (hull u).2.1 ((hull u).1+(hull v).2.1),
        max (hull u).2.2 ((hull u).1+(hull v).2.2)) := by
    induction u with
    | nil =>
      rcases e : hull v with ⟨d,l,h⟩; have bounds := cap v; simp only [e] at bounds
      simp [hull,e,min_eq_right bounds.1,max_eq_right bounds.2.1]
    | cons c u ih => rcases e : hull u with ⟨d,l,h⟩
                     rcases f : hull v with ⟨v',a,b⟩; cases c <;> simp [hull,ih,e,f] <;> omega
  generalize eq : hull w=z; obtain ⟨d,l,h⟩ := z
  have power (k : Nat) : hull (List.replicate (k+1) w).flatten=
      (((k+1:Nat):Int)*d,l+k*min 0 d,h+k*max 0 d) := by
    induction k with
    | zero => simp [eq]
    | succ k ih =>
      rw [List.replicate_succ,List.flatten_cons,cat,ih,eq]
      by_cases sign : 0≤d
      · have pos := mul_nonneg (show (0:Int)≤k by positivity) sign
        simp [min_eq_left sign,max_eq_right sign,min_eq_left (by omega : l≤d+l),
          max_eq_right (by omega : h≤d+(h+k*d))]; constructor <;> ring
      · have sd : d≤0 := by omega
        have neg := mul_nonpos_of_nonneg_of_nonpos (show (0:Int)≤k by positivity) sd
        simp [min_eq_right sd,max_eq_left sd,min_eq_right (by omega : d+(l+k*d)≤l),
          max_eq_left (by omega : d+h≤h)]; constructor <;> ring
  rw [power]; dsimp only; refine ⟨fun x i => by simpa only [eq] using cover w x i,rfl,rfl,rfl,?_⟩
  cases le_total 0 d <;>
    simp_all [min_def,max_def,abs_of_nonneg,abs_of_nonpos] <;> ring

end HeadFootprint
