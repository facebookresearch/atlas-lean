/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-! # Windowed head turns with residual leg quotas -/

@[expose] public section
namespace TurnQuota
open Finset

/-- **Record the maximum disjoint demand in a prefix of legs.**
Each leg joins two consecutive turns. Disjoint legs have no common turn.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives tape
addresses. The prefix packing value is local. Defined here. -/
def pack (d : Nat → Nat) : Nat → Nat
  | 0 => 0 | 1 => d 0 | k+2 => max (pack d (k+1)) (pack d k+d (k+1))

/-- **The possible total outward adjustments form an interval with a disjoint-leg lower endpoint.**
Number the turns zero through $n$. Each peak can move towards larger addresses,
each valley towards smaller ones. A turn may move an integral amount up to its
cap. On each leg the sum of the two endpoint adjustments must meet a prescribed
residual demand; each incident cap is at least that leg's demand. At fixed end
addresses one extra unit at an internal turn adds two units of travel. The minimum
sum of adjustments is the largest sum of demands of pairwise disjoint legs, and
every integer from this minimum through the sum of the caps is attainable.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape positions. The adjacent-demand packing and full adjustment spectrum are local.
Proved here. -/
theorem spectrum (n : Nat) (d cap : Nat → Nat) (fit : ∀ i < n, d i ≤ cap i ∧ d i ≤ cap (i + 1)) :
    let ok := fun k (x : Nat → Nat) => ∀ i < k,d i≤x i+x (i+1)
    let legal := fun k (S : Finset Nat) => S ⊆ range k ∧ ∀ i ∈ S,i+1 ∉ S
    (∃ S,legal n S ∧ (∑ i ∈ S,d i)=pack d n) ∧
      (∀ S,legal n S → (∑ i ∈ S,d i)≤pack d n) ∧
      ∀ t,(∃ x,(∀ i ≤ n,x i≤cap i) ∧ ok n x ∧ (∑ i ∈ range (n+1),x i)=t) ↔
        pack d n≤t ∧ t≤∑ i ∈ range (n+1),cap i := by
  classical
  intro ok legal
  let x : Nat → Nat := fun i => pack d i - pack d (i-1)
  have step k : pack d k≤pack d (k+1) := by cases k <;> simp [pack]
  have recurrence i : x i+x (i+1)=max (x i) (d i) := by
    cases i with
    | zero => simp [x,pack]
    | succ k => simp only [x,Nat.add_one_sub_one,pack]; have := step k; omega
  have sum k : (∑ i ∈ range (k+1),x i)=pack d k := by
    induction k with
    | zero => simp [x,pack]
    | succ k ih => rw [sum_range_succ,ih]; dsimp [x]; have := step k; omega
  have feasible : ok n x := fun i _ => (le_max_right ..).trans (recurrence i).symm.le
  have caps i (hi : i≤n) : x i≤cap i := by
    cases i with
    | zero => simp [x]
    | succ k => have e := recurrence k; have low := (fit k (by omega)).2; omega
  have bound k (a : Nat → Nat) (cov : ok k a) : pack d k≤∑ i ∈ range (k+1),a i := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _|k; · simp [pack]
      rcases k with _|k; · simpa [pack,sum_range_succ] using cov 0 (by omega)
      have h1 := ih (k+1) (by omega) (fun i hi => cov i (by omega))
      have h0 := ih k (by omega) (fun i hi => cov i (by omega))
      have edge := cov (k+1) (by omega)
      change d (k+1)≤a (k+1)+a (k+2) at edge
      rw [sum_range_succ,sum_range_succ]
      rw [sum_range_succ] at h1
      rw [pack]; apply max_le <;> omega
  have witness k : ∃ S,legal k S ∧ (∑ i ∈ S,d i)=pack d k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _|k; · exact ⟨∅,⟨empty_subset _,by simp⟩,rfl⟩
      rcases k with _|k; · exact ⟨{0},⟨by decide,by decide⟩,by simp [pack]⟩
      by_cases old : pack d k+d (k+1)≤pack d (k+1)
      · obtain ⟨S,⟨sub,sep⟩,e⟩ := ih (k+1) (by omega)
        exact ⟨S,⟨sub.trans (range_mono (by omega)),sep⟩,by rw [pack,max_eq_left old,e]⟩
      · obtain ⟨S,⟨sub,sep⟩,e⟩ := ih k (by omega)
        have limit i (m : i ∈ S) := mem_range.mp (sub m)
        have fresh : k+1 ∉ S := fun m => by have := limit _ m; omega
        refine ⟨insert (k+1) S,⟨?_,?_⟩,?_⟩
        · intro i im; rcases mem_insert.mp im with rfl|m <;> apply mem_range.mpr
          · omega
          · exact Nat.lt_trans (limit _ m) (by omega)
        · intro i m bad; rcases mem_insert.mp m with eq|m <;> rcases mem_insert.mp bad with eq'|m'
          all_goals first
            | omega
            | exact sep _ m m'
            | have := limit _ m'; omega
            | have := limit _ m; omega
        · rw [sum_insert fresh,e,pack,max_eq_right (by omega)]; omega
  obtain ⟨W,well,val⟩ := witness n; refine ⟨⟨W,well,val⟩,?_,?_⟩
  · intro S h; obtain ⟨sub,sep⟩ := h
    let R := S.image Nat.succ
    have dis : Disjoint S R := disjoint_left.mpr (by
      intro i m im; obtain ⟨j,jm,rfl⟩ := mem_image.mp im; exact sep _ jm m)
    have small : S ∪ R ⊆ range (n+1) := by
      intro i im; rcases mem_union.mp im with m|m
      · exact range_mono (by omega) (sub m)
      · obtain ⟨j,jm,rfl⟩ := mem_image.mp m
        exact mem_range.mpr (by have := mem_range.mp (sub jm); omega)
    calc
      _ ≤ ∑ i ∈ S,(x i+x (i+1)) := sum_le_sum (fun i m => feasible i (mem_range.mp (sub m)))
      _ = ∑ i ∈ S ∪ R,x i := by
        rw [sum_union dis,sum_add_distrib]; congr 1
        exact (sum_image (fun i _ j _ h => Nat.succ.inj h)).symm
      _ ≤ _ := (sum_le_sum_of_subset small).trans_eq (sum n)
  · intro t; constructor
    · rintro ⟨a,cov,leg,rfl⟩
      exact ⟨bound _ _ leg,sum_le_sum (fun i m => cov i (by have := mem_range.mp m; omega))⟩
    · rintro ⟨lo,hi⟩; induction t,lo using Nat.le_induction with
      | base => exact ⟨x,caps,feasible,sum _⟩
      | succ t ge ih =>
        obtain ⟨a,cov,leg,eq⟩ := ih (by omega)
        obtain ⟨j,jm,lt⟩ : ∃ j ∈ range (n+1),a j<cap j := by
          by_contra! no; have h := sum_le_sum (s:=range (n+1)) no; omega
        let y := fun i => a i+(if i=j then 1 else 0)
        refine ⟨y,?_,?_,?_⟩
        · intro i iL; by_cases ij : i=j <;> simp_all [y]
        · intro i il; have A := leg i il; dsimp [y]; omega
        · simp [y,sum_add_distrib,jm,eq]

/-- **Actual alternating head travel fills every other integer between two explicit budgets.**
The baseline coordinate is signed outward: a nonnegative adjustment moves an even
turn right and an odd turn left. The first and last positions are fixed, each leg
has a nonnegative minimum directed length, and every residual leg demand fits
both incident caps. A total bill is achievable exactly when it is the baseline
signed sum plus twice an integer between the disjoint-leg packing value and the
sum of the turn caps. Travel is measured by absolute differences of actual cells;
negative baseline coordinates and coincident turns are allowed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
addressed head moves. The exact travel budgets are local. Proved here. -/
theorem travel (n : Nat) (base : Nat → ℤ) (room need : Nat → Nat) (start : room 0 = 0)
    (stop : room n = 0)
    (fit : ∀ i < n, (need i - base i - base (i + 1)).toNat ≤ min (room i) (room (i + 1))) (B : ℤ) :
    let demand := fun i => ((need i:ℤ)-base i-base (i+1)).toNat
    let pos := fun (x : Nat → Nat) i => if i%2=0 then base i+x i else -(base i+x i)
    let directed := fun (x : Nat → Nat) i => base i+base (i+1)+x i+x (i+1)
    (∃ x,(∀ i ≤ n,x i≤room i) ∧ (∀ i<n,(need i:ℤ)≤directed x i) ∧
      (∑ i ∈ range n,|pos x (i+1)-pos x i|)=B) ↔
      ∃ t : Nat,pack demand n≤t ∧ t≤(∑ i ∈ range (n+1),room i) ∧
        B=(∑ i ∈ range n,(base i+base (i+1)))+2*t := by
  intro demand pos directed
  have app := (spectrum n demand room (fun i m => le_min_iff.mp (fit i m))).2.2
  have leg x i : (need i:ℤ)≤directed x i ↔ demand i≤x i+x (i+1) := by
    dsimp [demand,directed]; rw [Int.toNat_le]; push_cast; omega
  have bill x (cap : ∀ i ≤ n,x i≤room i) (ok : ∀ i<n,(need i:ℤ)≤directed x i) :
      (∑ i ∈ range n,|pos x (i+1)-pos x i|)=
        (∑ i ∈ range n,(base i+base (i+1)))+2*((∑ i ∈ range (n+1),x i) : Nat) := by
    have eq i (m : i ∈ range n) : |pos x (i+1)-pos x i|=directed x i := by
      have g := ok i (mem_range.mp m); dsimp [directed] at g ⊢; dsimp [pos]; rw [abs_eq_max_neg]
      split_ifs <;> omega
    rw [sum_congr rfl eq]; simp only [directed,sum_add_distrib]
    have a : x 0=0 := by have h := cap 0 (Nat.zero_le _); omega
    have b : x n=0 := by have h := cap n le_rfl; omega
    have L := sum_range_succ (fun i => (x i:ℤ)) n
    have R := sum_range_succ' (fun i => (x i:ℤ)) n
    simp only [a,Nat.cast_zero,add_zero] at R
    simp only [b,Nat.cast_zero,add_zero] at L
    push_cast; rw [←L,←R]; ring
  constructor
  · rintro ⟨x,cap,ok,rfl⟩; have b := (app _).1 ⟨x,cap,fun i m => (leg ..).1 (ok i m),rfl⟩
    exact ⟨_,b.1,b.2,bill _ cap ok⟩
  · rintro ⟨t,l,h,e⟩; obtain ⟨x,cap,g,hx⟩ := (app _).2 ⟨l,h⟩
    have ok i (m : i<n) := (leg x i).2 (g i m)
    exact ⟨x,cap,ok,by rw [bill x cap ok,hx,e]⟩

end TurnQuota
