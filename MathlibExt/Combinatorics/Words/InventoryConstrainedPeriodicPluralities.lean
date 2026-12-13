/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

/-! # Plurality repair with a prescribed period inventory -/

@[expose] public section
namespace PeriodQuota
open Finset

/-- **A column score counts unchanged positions if that letter is repeated in the repair.**
Each row is a consecutive complete period block of the received word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, finite words and indexed factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite words. The column score is local. Defined here. -/
def score {R J A : Type*} [Fintype R] [DecidableEq A] (w : R → J → A) (j : J) (a : A) :=
  (univ.filter (fun i => w i j=a)).card

/-- **A repair pays one substitution whenever the periodic column letter differs from the input.**
The period positions are labeled; two occurrences of a prescribed inventory letter
can be allocated to different positions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, finite words and indexed factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
indexed words. The periodic substitution cost is local. Defined here. -/
def cost {R J A : Type*} [Fintype R] [Fintype J] [DecidableEq A] (w : R → J → A) (f : J → A) :=
  ∑ j,(univ.filter (fun i => w i j ≠ f j)).card

open scoped Classical in
/-- **Hall's test decides whether a prescribed inventory attains the plurality bound.**
With finitely many rows and columns and a finite nonempty alphabet, for any set of columns pool
the named inventory slots bearing a maximizing letter
for at least one of those columns. There must be at least as many such slots as
columns in the set. This accounts for ties and repeated inventory letters. Equality
for a particular allocation means that every assigned slot is a maximizing one.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, finite words and indexed factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives word
positions. The exact inventory obstruction is local. Proved here. -/
theorem repair {R J A : Type*} [Fintype R] [Fintype J] [Fintype A] [Nonempty A] [DecidableEq A]
    (w : R → J → A) (tokens : J → A) :
    let top := fun j => (univ : Finset A).sup (score w j)
    let floor' := ∑ j,(Fintype.card R-top j)
    let available := fun j => (univ : Finset J).filter (fun s => score w j (tokens s)=top j)
    IsLeast {b | ∃ f,cost w f=b} floor' ∧
      (∀ p : Equiv.Perm J,cost w (tokens ∘ p)=floor' ↔ ∀ j,p j ∈ available j) ∧
      ((∃ p : Equiv.Perm J,cost w (tokens ∘ p)=floor') ↔
        ∀ S : Finset J,S.card ≤ (S.biUnion available).card) := by
  classical
  intro top floor' available
  have hit j : ∃ a,top j=score w j a := by
    obtain ⟨a,am,mx⟩ := exists_max_image (univ : Finset A) (score w j) univ_nonempty
    exact ⟨a,le_antisymm (Finset.sup_le mx) (le_sup (f:=score w j) am)⟩
  have small j a : score w j a ≤ top j := le_sup (f:=score w j) (mem_univ a)
  have cap j : top j ≤ Fintype.card R := by
    obtain ⟨a,eq⟩  := hit j; rw [eq]
    simpa only [score,card_univ] using (card_filter_le (univ : Finset R) (fun i => w i j=a))
  have bill f : cost w f=∑ j,(Fintype.card R-score w j (f j)) := by
    apply sum_congr rfl; intro j _
    have eq := card_filter_add_card_filter_not (s:=(univ : Finset R)) (fun i => w i j=f j)
    rw [card_univ] at eq; dsimp only [score]
    exact Nat.eq_sub_of_add_eq (by simpa only [Nat.add_comm] using eq)
  have lb f : floor' ≤ cost w f := by
    rw [bill]; exact sum_le_sum (fun j _ => Nat.sub_le_sub_left (small j (f j)) _)
  have equal f : cost w f=floor' ↔ ∀ j,score w j (f j)=top j := by
    rw [bill]; dsimp only [floor']; constructor
    · intro h j
      have pt i (_ : i ∈ (univ : Finset J)) := Nat.sub_le_sub_left (small i (f i)) (Fintype.card R)
      have e := (sum_eq_sum_iff_of_le pt).1 h.symm j (mem_univ _)
      have := cap j; have := small j (f j); omega
    · intro all'; exact sum_congr rfl (fun i _ => by rw [all'])
  choose f hf using hit
  have alloc (p : Equiv.Perm J) : cost w (tokens ∘ p)=floor' ↔ ∀ j,p j ∈ available j := by
    rw [equal]; simp only [available,mem_filter,mem_univ,true_and,Function.comp_apply]
  refine ⟨⟨⟨f,(equal _).2 (fun j => (hf j).symm)⟩,?_⟩,alloc,?_⟩
  · rintro _ ⟨u,rfl⟩; exact lb u
  · rw [all_card_le_biUnion_card_iff_exists_injective]; constructor
    · rintro ⟨p,h⟩; exact ⟨p,p.injective,(alloc _).1 h⟩
    · rintro ⟨g,inj,good⟩; let p := Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩
      exact ⟨p,(alloc _).2 good⟩

end PeriodQuota
