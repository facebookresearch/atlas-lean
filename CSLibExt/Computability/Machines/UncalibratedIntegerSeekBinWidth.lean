/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Quantized ordered seeks with an unknown integer bin width -/

@[expose] public section
namespace SeekBin
open Finset

/-- **A report counts complete bins traversed from the earlier to the later site.**
The addresses are integers in the nonnegative half tape. Only positive widths
and pairs in increasing order are used in the inverse problem.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes give
addressed tape cells. The binned distance is local. Defined here. -/
def bins {I : Type*} (x : I → Nat) (w : Nat) (i j : I) := (x j-x i)/w

private theorem divide (a b r s w : Nat) (pos : 0 < w) (rw' : r < w) (sw : s < w)
    (ordered : a * w + r ≤ b * w + s) :
    (b*w+s-(a*w+r))/w=b-a-(if s<r then 1 else 0) := by
  have ab : a≤b := by
    by_contra! bad; have h:=Nat.mul_le_mul_right w (show b+1≤a by omega)
    rw [Nat.succ_mul] at h; omega
  rcases Nat.exists_eq_add_of_le ab with ⟨d,rfl⟩
  rw [Nat.add_mul]; by_cases sr : s<r
  · have dpos : 0<d := by by_contra! z; simp [show d=0 by omega] at ordered; omega
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero dpos.ne'
    have eq : a*w+((k+1)*w)+s-(a*w+r)=k*w+(w+s-r) := by rw [Nat.succ_mul]; omega
    rw [eq,Nat.mul_comm k w,Nat.mul_add_div pos]
    rw [Nat.div_eq_of_lt (by omega : w+s-r<w)]; simp [sr]
  · have eq : a*w+d*w+s-(a*w+r)=d*w+(s-r) := by omega
    rw [eq,Nat.mul_comm d w,Nat.mul_add_div pos,Nat.div_eq_of_lt (by omega : s-r<w)]; simp [sr]

/-- **All feasible positive widths form a ray whose first width is at most the number of gaps.**
There are finitely many ordered sites, one more than the positive number of
gaps, and the first address is zero. A feasible width must reproduce every
specified forward pair report on some nondecreasing natural addresses. Reports
may be missing and their index type need not be finite. If any width works,
every larger width works, and some width no greater than the gap count works.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape addresses. The resolution threshold and its realization are local. Proved here. -/
theorem widths (n : Nat) (positive : 0 < n) {J : Type*} (s t : J → Fin (n + 1))
    (forward : ∀ j, s j < t j) (read : J → Nat) :
    let feasible := fun w => 0 < w ∧ ∃ x : Fin (n+1) → Nat, x 0 = 0 ∧ Monotone x ∧
      ∀ j, bins x w (s j) (t j) = read j
    (∃ w, feasible w) → ∃ b, 0 < b ∧ b ≤ n ∧ ∀ w, feasible w ↔ b ≤ w := by
  classical
  intro feasible someWidth
  have move w (fit : feasible w) W (space : min w n ≤ W) : feasible W := by
    obtain ⟨wp,x,x0,mono,data⟩:=fit
    have Wp : 0<W := by omega
    let q:=fun i => x i/w; let r:=fun i => x i%w
    let vals:=univ.image (fun i : Fin n => r i.succ)
    let rank:=fun i : Fin (n+1) => (vals.filter (· < r i)).card
    have member i (ne : i≠0) : r i ∈ vals := by
      obtain ⟨j,rfl⟩:=Fin.exists_succ_eq.mpr ne; exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    have bound i : rank i<n := by
      by_cases eq : i=0
      · simpa [eq,rank,r,x0] using positive
      · have lt : vals.filter (· < r i) ⊂ vals := (ssubset_iff_of_subset (filter_subset ..)).2
            ⟨r i,member i eq,by simp⟩
        have cv : vals.card≤n := by
          simpa [vals] using card_image_le (s:=univ) (f:=fun j : Fin n => r j.succ)
        exact (card_lt_card lt).trans_le cv
    have ranks i j (ij : i<j) : rank j<rank i ↔ r j<r i := by
      constructor
      · intro h; by_contra! le; have sub : vals.filter (· < r i) ⊆ vals.filter (· < r j) := by
          intro a m; obtain ⟨v,l⟩:=mem_filter.mp m; exact mem_filter.mpr ⟨v,l.trans_le le⟩
        exact h.not_ge (card_le_card sub)
      · intro h; have j0 : j≠0 := by intro e; subst j; exact (Fin.not_lt_zero _) ij
        have sub : vals.filter (· < r j) ⊆ vals.filter (· < r i) := by
          intro a m; obtain ⟨v,l⟩:=mem_filter.mp m; exact mem_filter.mpr ⟨v,l.trans h⟩
        apply card_lt_card; apply (ssubset_iff_of_subset sub).2
        exact ⟨r j,mem_filter.mpr ⟨member j j0,h⟩,by simp⟩
    let R:=fun i => if w≤W then r i else rank i
    have small i : R i<W := by
      have orig : r i<w := Nat.mod_lt (x i) wp; have :=bound i
      dsimp [R]; split_ifs <;> omega
    have rel i j (ij : i < j) : R j < R i ↔ r j < r i := by
      dsimp [R]; split_ifs; · rfl
      exact ranks i j ij
    let X:=fun i => q i*W+R i
    have split i : x i=q i*w+r i := (Nat.div_add_mod' (x i) w).symm
    have mon : Monotone X := by
      intro i j le; rcases lt_or_eq_of_le le with lt|rfl; swap; · rfl
      have qle : q i≤q j := Nat.div_le_div_right (mono le)
      dsimp [X]; rcases lt_or_eq_of_le qle with qlt|eq
      · have m:=Nat.mul_le_mul_right W (show q i+1≤q j by omega); rw [Nat.succ_mul] at m
        have :=small i; omega
      · have m:=mono le; rw [split i,split j,eq] at m
        have rr : R i≤R j := by by_contra! bad; have :=(rel i j lt).1 bad; omega
        rw [eq]; omega
    refine ⟨Wp,X,by simp [X,R,q,r,rank,x0],mon,?_⟩; intro j
    let i:=s j; let k:=t j; have le:=(forward j).le
    have old:=divide (q i) (q k) (r i) (r k) w wp (Nat.mod_lt _ wp) (Nat.mod_lt _ wp)
      (by rw [←split i,←split k]; exact mono le)
    have new:=divide (q i) (q k) (R i) (R k) W Wp (small i) (small k) (mon le)
    simp only [rel i k (forward j)] at new; change (X k-X i)/W=read j
    rw [show (X k-X i)/W=(x k-x i)/w by dsimp [X]; rw [new,split k,split i,old]]
    exact data j
  let b:=Nat.find someWidth; have fb : feasible b := Nat.find_spec someWidth
  refine ⟨b,fb.1,Nat.find_min' _ (move b fb n (min_le_right ..)),?_⟩
  exact fun w => ⟨fun h => Nat.find_min' _ h,fun h => move b fb w ((min_le_left ..).trans h)⟩

/-- **The gap-count cutoff is sharp even when each single gap occupies zero full bins.**
On a line with a positive number n of gaps, the first address is zero. Require
every adjacent reading to vanish and the end-to-end reading to be n minus one.
Exactly the positive integer widths at least n permit nondecreasing natural
addresses with these readings.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
ordered tape motion. The sharp family is local. Proved here. -/
theorem sharp (n w : Nat) (np : 0 < n) (wp : 0 < w) :
    (∃ x : Nat → Nat, x 0 = 0 ∧ Monotone x ∧ (∀ i < n, bins x w i (i+1)=0) ∧
      bins x w 0 n=n-1) ↔ n ≤ w := by
  constructor
  · rintro ⟨x,x0,mon,adj,last⟩
    have cap i (h : i≤n) : x i ≤ i*(w-1) := by
      induction i with
      | zero => simp [x0]
      | succ i ih =>
        have g:=adj i (by omega); dsimp [bins] at g
        have l : x (i+1)-x i<1*w := (Nat.div_lt_iff_lt_mul wp).mp (by omega)
        rw [Nat.succ_mul]; have :=ih (by omega); omega
    have lb : (n-1)*w≤x n := by
      dsimp [bins] at last; rw [x0,Nat.sub_zero] at last
      exact (Nat.le_div_iff_mul_le wp).mp last.ge
    have c:=cap n le_rfl; rw [Nat.mul_sub_left_distrib,Nat.mul_one] at c
    rw [Nat.sub_one_mul] at lb; have N:=Nat.le_mul_of_pos_right n wp
    have W:=Nat.le_mul_of_pos_left w np; omega
  · intro h; refine ⟨fun i => i*(w-1),by simp,fun _ _ le => Nat.mul_le_mul_right _ le,?_,?_⟩
    · intro i _; simp [bins,Nat.succ_mul,Nat.div_eq_of_lt (by omega : w-1<w)]
    · simp only [bins,Nat.zero_mul,Nat.sub_zero]; apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.sub_one_mul]; omega
      · rw [show n-1+1=n by omega]; rw [Nat.mul_sub_left_distrib,Nat.mul_one];
        have :=Nat.le_mul_of_pos_right n wp; omega

end SeekBin
