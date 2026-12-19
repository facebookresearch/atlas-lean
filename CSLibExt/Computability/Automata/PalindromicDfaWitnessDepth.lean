/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.List.Palindrome
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Palindromic witnesses from a bounded state-pair closure -/

@[expose] public section
namespace PalDepth
open Finset

/-- **A pair at layer zero reads an empty or a one-letter center.**
Later layers retain the old pairs and allow one matching letter on both ends.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
specifies word transitions. Defined here. -/
def layer {A Q : Type*} (M : DFA A Q) : Nat → Q → Q → Prop
  | 0,p,q => p=q ∨ ∃ a,M.step p a=q
  | d+1,p,q => layer M d p q ∨ ∃ a r,layer M d (M.step p a) r ∧ M.step r a=q

/-- **A stationary layer supplies bounded witnesses for all palindromic state pairs.**
With $N$ states and $c$ center pairs, some depth $d$ at most $N^2-c$ already describes
all pairs joined by a palindrome. Each such pair has a palindrome of length at most
$2d+1$. At any depth a stationary layer is equivalent to completeness, even if there
are infinitely many possible letters. Empty words are included.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes deterministic word runs. Proved here. -/
theorem bound {A Q : Type*} [Fintype Q] (M : DFA A Q) :
    let _ := Classical.decPred (fun z : Q × Q => layer M 0 z.1 z.2)
    let C := (univ.filter (fun z : Q × Q => layer M 0 z.1 z.2)).card
    let pal := fun p q => ∃ w : List A,w.Palindrome ∧ M.evalFrom p w=q
    (∀ d,(∀ p q,layer M (d+1) p q → layer M d p q) ↔ ∀ p q,layer M d p q ↔ pal p q) ∧
    ∃ d≤(Fintype.card Q)^2-C,(∀ p q,layer M d p q ↔ pal p q) ∧
      ∀ p q,pal p q ↔ ∃ w : List A,w.Palindrome ∧ M.evalFrom p w=q ∧ w.length≤2*d+1 := by
  classical
  intro _ C pal
  have witness (d p q) (h : layer M d p q) :
      ∃ w : List A,w.Palindrome ∧ M.evalFrom p w=q ∧ w.length≤2*d+1 := by
    induction d generalizing p q with
    | zero => rcases h with rfl|⟨a,rfl⟩
              · exact ⟨[],.nil,rfl,by simp⟩
              · exact ⟨[a],.singleton _,rfl,by simp⟩
    | succ d ih => rcases h with h|⟨a,r,h,ar⟩
                   · obtain ⟨w,wp,eq,le⟩ := ih _ _ h; exact ⟨w,wp,eq,by omega⟩
                   · obtain ⟨w,wp,eq,le⟩ := ih _ _ h
                     exact ⟨a::(w++[a]),.cons_concat a wp,
                       by simpa [DFA.evalFrom_append_singleton,eq] using ar,
                       by simp; omega⟩
  have inc (i j) (le : i≤j) {p q} (h : layer M i p q) : layer M j p q := by
    induction le with | refl => exact h | step _ ih => exact Or.inl ih
  have stable (d) : (∀ p q,layer M (d+1) p q → layer M d p q) ↔
      ∀ p q,layer M d p q ↔ pal p q := by
    constructor
    · intro close p q; constructor
      · intro h; obtain ⟨w,wp,eq,_⟩ := witness _ _ _ h; exact ⟨w,wp,eq⟩
      · rintro ⟨w,wp,rfl⟩; induction wp generalizing p with
        | nil => exact inc 0 d (Nat.zero_le _) (Or.inl rfl)
        | singleton a => exact inc 0 d (Nat.zero_le _) (Or.inr ⟨a,rfl⟩)
        | cons_concat a hp ih => apply close; apply Or.inr; refine ⟨a,_,ih (M.step p a),?_⟩
                                 simp [DFA.evalFrom_append_singleton]
    · intro full p q h; obtain ⟨w,wp,eq,_⟩ := witness _ _ _ h; exact (full p q).2 ⟨w,wp,eq⟩
  let S (i) := univ.filter (fun z : Q × Q => layer M i z.1 z.2)
  have mono (i) : S i ⊆ S (i+1) := by
    intro z m; exact mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp m).2⟩
  let K := (Fintype.card Q)^2-C
  have someD : ∃ d≤K,S (d+1) ⊆ S d := by
    by_contra! no
    have grow (d) (le : d≤K+1) : C+d≤(S d).card := by
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih => have strict := card_lt_card (show S d ⊂ S (d+1) from ⟨mono d,no d (by omega)⟩)
                     have prev := ih (by omega); omega
    have top := grow (K+1) le_rfl; have cap := card_le_univ (S (K+1))
    rw [Fintype.card_prod,←pow_two] at cap
    dsimp only [K] at top cap; omega
  obtain ⟨d,dk,sd⟩ := someD; refine ⟨stable,d,dk,?_⟩
  have done := (stable d).1
    (fun p q h => (mem_filter.mp (sd (mem_filter.mpr ⟨mem_univ (p,q),h⟩))).2)
  refine ⟨done,?_⟩; intro p q
  exact ⟨fun h => witness d p q ((done p q).2 h),fun ⟨w,wp,eq,_⟩ => ⟨w,wp,eq⟩⟩

end PalDepth
