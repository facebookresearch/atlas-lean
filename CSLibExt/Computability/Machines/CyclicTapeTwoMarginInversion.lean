/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Boundary margins of a phase-shifted closed tape sweep -/

@[expose] public section
namespace PhaseMargin
open Finset

/-- **An admissible start leaves enough room on both sides for every cell in the sweep.**
The trace gives the head position at each phase of one full closed program. Starting
at phase $i$ translates every later position by minus the position at that phase.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape positions and unit moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
tape coordinates. This whole-program observation is local. Defined here. -/
def Fits {n : Nat} (p : ZMod n → Int) (i : ZMod n) (L R : Int) :=
  ∀ k : ZMod n,-L ≤ p (i+k)-p i ∧ p (i+k)-p i ≤ R

/-- **The recorded left and right margins are separately least among simultaneous feasible pairs.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape positions and unit moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
tape coordinates. The two-margin record is local. Defined here. -/
def Records {n : Nat} (p : ZMod n → Int) (L R : ZMod n → Int) := ∀ i,Fits p i (L i) (R i) ∧
  ∀ x y,Fits p i x y → L i ≤ x ∧ R i ≤ y

/-- **Phase-indexed margins recognize a closed sweep and determine its unit moves.**
Their sum must be constant, each margin must be nonnegative and vanish somewhere,
and consecutive left-margin changes must be unit moves, including wraparound. These
conditions suffice. In every realization, left margin is the head trace translated
so its minimum is zero. Thus the per-clock displacement is identified even when
many phases share either extremum.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape positions and unit moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
provides unit tape moves. The phase inverse and exact margins are local. Proved here. -/
theorem invert {n : Nat} [NeZero n] (L R : ZMod n → Int) :
    let unit := fun (p : ZMod n → Int) => ∀ i,|p (i+1)-p i|=1
    let good := (∀ i,0 ≤ L i ∧ 0 ≤ R i) ∧ (∃ i,L i=0) ∧ (∃ i,R i=0) ∧
      (∀ i,L i+R i=L 0+R 0) ∧ unit L
    ((∃ p,unit p ∧ Records p L R) ↔ good) ∧
      ∀ p q,Records p L R → (Records q L R ↔ ∃ a : Int,∀ i,q i=p i+a) := by
  intro unit good
  let pops (p : ZMod n → Int) := univ.image p
  have non (p) : (pops p).Nonempty := ⟨_,mem_image_of_mem p (mem_univ 0)⟩
  let lo p := (pops p).min' (non p); let hi p := (pops p).max' (non p)
  have low (p) (i) : lo p ≤ p i := min'_le _ _ (mem_image_of_mem _ (mem_univ i))
  have high (p) (i) : p i ≤ hi p := le_max' _ _ (mem_image_of_mem _ (mem_univ i))
  have atL (p) : ∃ i,p i=lo p := by
    obtain ⟨i,_,h⟩ := mem_image.mp (min'_mem (pops p) (non p)); exact ⟨i,h⟩
  have atR (p) : ∃ i,p i=hi p := by
    obtain ⟨i,_,h⟩ := mem_image.mp (max'_mem (pops p) (non p)); exact ⟨i,h⟩
  have fits (p i l r) : Fits p i l r ↔ p i-lo p ≤ l ∧ hi p-p i ≤ r := by
    constructor
    · intro h; obtain ⟨a,e⟩ := atL p; obtain ⟨b,g⟩ := atR p
      have l := (h (a-i)).1; have r := (h (b-i)).2; simp [e,g] at l r; omega
    · rintro ⟨l,r⟩ k; have a := low p (i+k); have b := high p (i+k); omega
  have exact' p : Records p L R ↔ ∀ i,L i=p i-lo p ∧ R i=hi p-p i := by
    constructor
    · intro h i; have min' := (h i).2 _ _ ((fits ..).2 ⟨le_rfl,le_rfl⟩)
      have bounds := (fits ..).1 (h i).1; omega
    · intro h i; obtain ⟨l,r⟩ := h i; rw [l,r]
      exact ⟨(fits ..).2 ⟨le_rfl,le_rfl⟩,fun x y => (fits p i x y).1⟩
  constructor
  · constructor
    · rintro ⟨p,m,ok⟩; have data :=  (exact' p).1 ok
      obtain ⟨a,h⟩ := atL p; obtain ⟨b,g⟩ := atR p
      refine ⟨fun i => by have v := data i; have l := low p i; have r := high p i; omega,
        ⟨a,by rw [(data a).1,h]; omega⟩,⟨b,by rw [(data b).2,g]; omega⟩,?_,?_⟩
      · intro i; have v := data i; have z := data 0; omega
      · intro i; rw [(data (i+1)).1,(data i).1]; simpa only [sub_sub_sub_cancel_right] using m i
    · rintro ⟨nn,⟨a,la⟩,⟨b,rb⟩,sum,m⟩; refine ⟨L,m,(exact' _).2 ?_⟩
      have bot : lo L=0 := by obtain ⟨j,e⟩ := atL L; have := (nn j).1; have k := low L a; omega
      have top : hi L=L 0+R 0 := by
        obtain ⟨j,e⟩ := atR L; have z := sum j; have r := (nn j).2
        have k := high L b; have g := sum b; omega
      intro i; have h := sum i; omega
  · intro p q hp; constructor
    · intro hq; refine ⟨lo q-lo p,?_⟩; intro i
      have l := ((exact' _).1 hp i).1; have r := ((exact' _).1 hq i).1; omega
    · rintro ⟨a,shift⟩; have same i x y : Fits q i x y ↔ Fits p i x y := by
        simp only [Fits,shift,add_sub_add_right_eq_sub]
      intro i; exact ⟨(same ..).2 (hp i).1,fun x y h => (hp i).2 x y ((same ..).1 h)⟩

end PhaseMargin
