/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Lex
import Mathlib.Tactic

/-! # Dictionary ordering and the cost of front coding -/

@[expose] public section
namespace FrontBill
open Finset

/-- **Each emitted letter ends one nonempty prefix of its word.**
When the preceding word shares this prefix the encoder need not emit its final letter.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
indexed words. The prefix accounting convention is local. Defined here. -/
def prefixes {A : Type*} [DecidableEq A] (w : List A) : Finset (List A) :=
  (Icc 1 w.length).image (fun i => w.take i)

private theorem pref {A : Type*} [DecidableEq A] (p w : List A) :
    p ∈ prefixes w ↔ p≠[] ∧ p <+: w := by
  constructor
  · intro m; obtain ⟨i,im,rfl⟩ := mem_image.mp m; obtain ⟨a,b⟩ := mem_Icc.mp im
    exact ⟨fun e => by have s := congrArg List.length e; simp [Nat.min_eq_left b] at s; omega,
      List.take_prefix ..⟩
  · rintro ⟨ne,h⟩; exact mem_image.mpr ⟨p.length,mem_Icc.mpr
      ⟨List.length_pos_iff.mpr ne,h.length_le⟩, (List.prefix_iff_eq_take.mp h).symm⟩

private def starts (s : Finset Nat) := s.filter (fun i => i=0 ∨ i-1 ∉ s)

private theorem runs (s : Finset Nat) (pos : s.Nonempty) : 1≤(starts s).card ∧
    ((starts s).card=1 ↔ ∀ a ∈ s,∀ b ∈ s,∀ k,a≤k → k≤b → k ∈ s) := by
  let a := s.min' pos; have am : a ∈ s := min'_mem ..
  have start : a ∈ starts s := by
    apply mem_filter.mpr; refine ⟨am,?_⟩; by_cases hz : a=0; · exact Or.inl hz
    right; intro m; have small := min'_le s _ m; change a≤a-1 at small; omega
  refine ⟨card_pos.mpr ⟨_,start⟩,?_⟩; constructor
  · intro one; obtain ⟨z,eq⟩ := card_eq_one.mp one
    have only {i} (m : i ∈ starts s) : i=a := by
      rw [eq,mem_singleton] at m start; exact m.trans start.symm
    have fill b (bm : b ∈ s) k (ak : a≤k) (kb : k≤b) : k ∈ s := by
      induction b with
      | zero => simpa [show k=0 by omega] using bm
      | succ b ih =>
        by_cases last : k=b+1; · simpa [last] using bm
        have prev : b ∈ s := by
          by_contra bad; have m : b+1 ∈ starts s := mem_filter.mpr ⟨bm,Or.inr (by simpa using bad)⟩
          have e := only m; omega
        exact ih prev (by omega)
    intro x xm y ym k xk ky; exact fill y ym k ((min'_le s _ xm).trans xk) ky
  · intro convex; apply card_eq_one.mpr; refine ⟨a,?_⟩; ext k; rw [mem_singleton]; constructor
    · intro m; obtain ⟨km,edge⟩ := mem_filter.mp m; have ak : a≤k := min'_le s _ km
      by_contra ne; rcases edge with zero|gap; · omega
      exact gap (convex a am k km (k-1) (by omega) (by omega))
    · rintro rfl; exact start

/-- **The front-coding bill reaches one letter per distinct prefix exactly for contiguous classes.**
Charge the first word in full; later words pay for their suffix beyond the part shared
with the immediately preceding word. Equality in the prefix lower bound allows ties
and repeated words. In particular a lexicographically sorted dictionary attains it.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
word positions and substrings. The cost characterization is local. Proved here. -/
theorem optimal {A : Type*} [LinearOrder A] (w : Nat → List A) (n : Nat) :
    let P := fun i => prefixes (w i)
    let V := (range n).biUnion P
    let S := fun p => (range n).filter (fun i => p ∈ P i)
    let bill := ∑ i ∈ range n,(P i \ (if i=0 then ∅ else P (i-1))).card
    V.card≤bill ∧ (bill=V.card ↔ ∀ p ∈ V,∀ a ∈ S p,∀ b ∈ S p,∀ k,a≤k → k≤b → k ∈ S p) ∧
      ((∀ a b,a≤b → b<n → w a≤w b) → bill=V.card) := by
  intro P V S bill
  have pos p (m : p ∈ V) : (S p).Nonempty := by
    obtain ⟨i,im,pm⟩ := mem_biUnion.mp m; exact ⟨i,mem_filter.mpr ⟨im,pm⟩⟩
  have cost : bill=∑ p ∈ V,(starts (S p)).card := by
    let hit := fun i p => p ∈ P i ∧ (i=0 ∨ p ∉ P (i-1))
    have row i (im : i ∈ range n) : P i \ (if i=0 then ∅ else P (i-1))=V.filter (hit i) := by
      ext p; have uv (pm : p ∈ P i) : p ∈ V := mem_biUnion.mpr ⟨i,im,pm⟩
      by_cases z : i=0
      · subst i; suffices p ∈ P 0 → p ∈ V by simpa [hit] using this
        exact uv
      · suffices p ∈ P i → p ∉ P (i-1) → p ∈ V by simpa [hit,z] using this
        exact fun h _ => uv h
    have col p : starts (S p)=(range n).filter (fun i => hit i p) := by
      ext i; simp only [starts,S,hit,mem_filter,mem_range]
      by_cases h : i<n
      · have ih : i-1<n := by omega
        simp [h,ih]
      · simp [h]
    dsimp only [bill]; calc
      _ = ∑ i ∈ range n,∑ p ∈ V,if hit i p then 1 else 0 := by
        apply sum_congr rfl; intro i im; rw [row i im,sum_boole]; simp
      _ = _ := by rw [sum_comm]; apply sum_congr rfl; intro p _; rw [sum_boole,col]; simp
  have eqv : bill=V.card ↔ ∀ p ∈ V,1=(starts (S p)).card := by
    rw [cost,eq_comm]; simpa using (sum_eq_sum_iff_of_le (s:=V) (f:=fun _ => 1)
      (g:=fun p => (starts (S p)).card) (fun p m => (runs _ (pos p m)).1))
  have criterion : bill=V.card ↔ ∀ p ∈ V,∀ a ∈ S p,∀ b ∈ S p,∀ k,a≤k → k≤b → k ∈ S p := by
    constructor
    · intro h p m; exact (runs _ (pos p m)).2.1 ((eqv.1 h p m).symm)
    · intro h; exact eqv.2 (fun p m => ((runs _ (pos p m)).2.2 (h p m)).symm)
  refine ⟨?_,criterion,?_⟩
  · rw [cost]; simpa using sum_le_sum (s:=V) (f:=fun _ => 1)
      (g:=fun p => (starts (S p)).card) (fun p pm => (runs _ (pos p pm)).1)
  · have conv (p x y z : List A) (px : p <+: x) (pz : p <+: z) (xy : x≤y) (yz : y≤z) : p <+: y := by
      obtain ⟨u,rfl⟩ := px; obtain ⟨v,rfl⟩ := pz
      induction p generalizing y with
      | nil => simp
      | cons a p ih => cases y with
        | nil => exact (not_le_of_gt (List.nil_lt_cons ..) xy).elim
        | cons b y =>
          have ab : a=b := by
            by_contra ne; rcases lt_or_gt_of_ne ne with h|h
            · exact (not_lt_of_ge yz) (List.Lex.rel h)
            · exact (not_lt_of_ge xy) (List.Lex.rel h)
          subst b; apply (List.prefix_cons_inj a).mpr; apply ih
          · exact le_of_not_gt (fun h => (not_lt_of_ge xy) (List.Lex.cons h))
          · exact le_of_not_gt (fun h => (not_lt_of_ge yz) (List.Lex.cons h))
    intro sort; apply criterion.2; intro p _ a am b bm k ak kb
    obtain ⟨ai,ap⟩ := mem_filter.mp am; obtain ⟨bi,bp⟩ := mem_filter.mp bm
    have kn := kb.trans_lt (mem_range.mp bi); apply mem_filter.mpr; refine ⟨mem_range.mpr kn,?_⟩
    exact (pref ..).2 ⟨((pref ..).1 ap).1,conv _ _ _ _ ((pref ..).1 ap).2 ((pref ..).1 bp).2
      (sort _ _ ak kn) (sort _ _ kb (mem_range.mp bi))⟩

end FrontBill
