/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

/-! # Nonblocking input controls on a finite safety region -/

@[expose] public section
namespace SafeMenu
open Finset

/-- **The allowed inputs at a state are the letters that stay inside a proposed region.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the transition map. Defined here. -/
def allowed {A Q : Type*} [Fintype A] [DecidableEq Q] (M : DFA A Q) (S : Finset Q) (q : Q) :=
  univ.filter (fun a => M.step q a ∈ S)

/-- **One pruning step removes states that cannot keep every compulsory input and some input.**
The compulsory set may be empty, but a retained state is not permitted to block.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic transitions. The pruning rule is local. Defined here. -/
def prune {A Q : Type*} [Fintype A] [DecidableEq A] [DecidableEq Q] (M : DFA A Q)
    (must : Q → Finset A) (S : Finset Q) : Finset Q :=
  S.filter (fun q => must q ⊆ allowed M S q ∧ (allowed M S q).Nonempty)

open scoped Classical in
/-- **Pruning gives the greatest safe nonblocking region and counts its control menus.**
The final region contains every maintainable subregion of the proposed safe set.
At each surviving state the possible menus lie between its compulsory letters and
its letters staying in the final region. If no letter is compulsory, remove the empty
choice. Choices are otherwise independent across states in that region.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite machines. The maximal region and menu census are local. Proved here. -/
theorem controls {A Q : Type*} [Fintype A] [DecidableEq A] [DecidableEq Q] (M : DFA A Q)
    (must : Q → Finset A) (S : Finset Q) :
    let step := prune M must; let K := step^[S.card] S
    let fits := fun (R : Finset Q) (f : R → Finset A) =>
      ∀ q : R,must q ⊆ f q ∧ f q ⊆ allowed M R q ∧ (f q).Nonempty
    K ⊆ S ∧ step K=K ∧ (∀ R ⊆ S,(∃ f,fits R f) → R ⊆ K) ∧
    ((univ : Finset (K → Finset A)).filter (fits K)).card=
      ∏ q : K,(2^((allowed M K q).card-(must q).card)-(if must q=∅ then 1 else 0)) := by
  classical
  intro step K fits
  have shrink (R) : step R ⊆ R := filter_subset ..
  have monot : Monotone step := by
    intro R T sub q qm; obtain ⟨rm,ok,⟨a,am⟩⟩ := mem_filter.mp qm
    have inc : allowed M R q ⊆ allowed M T q := by
      intro i im; exact mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp im).2⟩
    exact mem_filter.mpr ⟨sub rm,ok.trans inc,⟨a,inc am⟩⟩
  have stationary {R} (h : step R=R) (n : Nat) : step^[n] R=R := by
    induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply,h,ih]
  have stop (n : Nat) (R : Finset Q) (le : R.card ≤ n) : step (step^[n] R)=step^[n] R := by
    induction n generalizing R with
    | zero => have eq : R=∅ := card_eq_zero.mp (by omega); subst R; exact subset_empty.mp (shrink ∅)
    | succ n ih => by_cases fixed : step R=R
                   · rw [stationary fixed]; exact fixed
                   · have drop := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨shrink R,fixed⟩)
                     rw [Function.iterate_succ_apply]; exact ih _ (by omega)
  have fixed := stop S.card S le_rfl
  have down (n : Nat) : step^[n] S ⊆ S := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact (shrink _).trans ih
  refine ⟨down _,fixed,?_,?_⟩
  · intro R sub ⟨f,h⟩; have keep : R ⊆ step R := by
      intro q qm; obtain ⟨lo,hi,⟨a,am⟩⟩ := h ⟨q,qm⟩; exact mem_filter.mpr ⟨qm,lo.trans hi,⟨a,hi am⟩⟩
    have inc (n : Nat) : R ⊆ step^[n] S := by
      induction n with
      | zero => exact sub
      | succ n ih => rw [Function.iterate_succ_apply']; exact keep.trans (monot ih)
    exact inc _
  · let opts (q : K) := (Icc (must q) (allowed M K q)).erase ∅
    have eq : univ.filter (fits K)=Fintype.piFinset opts := by
      ext f; simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,opts,mem_erase,mem_Icc]
      simp only [fits,nonempty_iff_ne_empty]; grind
    rw [eq,Fintype.card_piFinset]; apply prod_congr rfl; intro q _
    have qm : q.val ∈ step K := fixed ▸ q.property
    have sub := (mem_filter.mp qm).2.1
    by_cases none : must q=∅
    · have em : ∅ ∈ Icc (must q) (allowed M K q) := by simp [none]
      dsimp only [opts]; rw [ite_eq_left none,card_erase_of_mem em,card_Icc_finset sub]
    · have em : ∅ ∉ Icc (must q) (allowed M K q) := by simp [none]
      dsimp only [opts]
      rw [ite_eq_right none,erase_eq_of_notMem em,card_Icc_finset sub,Nat.sub_zero]

end SafeMenu
