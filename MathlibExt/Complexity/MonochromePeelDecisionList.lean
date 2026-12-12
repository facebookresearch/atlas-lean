/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Consistency obstructions and safe greedy choices for first-match lists -/

@[expose] public section
namespace PeelList
open Finset

/-- **A first-match list emits the bit attached to the first true test or its default bit.**
Tests are chosen from a supplied Boolean menu. Repeating a guard is allowed but cannot
reach any additional input once its first occurrence has been passed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and observed bits, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes Boolean observations
and decisions. Defined here. -/
def eval {I X : Type*} (ask : I → X → Bool) (d : Bool) : List (I × Bool) → X → Bool
  | [],_ => d | (i,b)::s,x => if ask i x then b else eval ask d s x

/-- **A sample is consistent if a single first-match rule list and default classify all its rows.**
The same test values may occur on distinct identifiers, with no implicit assumption that
their required labels agree.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and observed bits, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives Boolean decisions on
test inputs. Defined here. -/
def Fits {I X : Type*} (ask : I → X → Bool) (v : X → Bool) (S : Finset X) :=
  ∃ (s : List (I × Bool)) (d : Bool),∀ x ∈ S,eval ask d s x=v x

/-- **An obstruction core is mixed and every nonempty guard slice in it is mixed.**
Mixed means there is no single correct constant label. An always-false guard on the
core imposes no condition. A core cannot be empty.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and observed bits, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies the binary
observation setting. Defined here. -/
def Core {I X : Type*} (ask : I → X → Bool) (v : X → Bool) (S : Finset X) :=
  (¬∃ b,∀ x ∈ S,v x=b) ∧ ∀ i b,(∃ x ∈ S,ask i x=true) → ¬∀ x ∈ S,ask i x=true → v x=b

/-- **A labelled sample admits a first-match decision list exactly when it contains no core.**
If it fits, some list of length at most its cardinality fits. Removing any nonempty,
monochromatic true slice leaves a sample that fits exactly when the original one did;
the choice of which such guard to peel cannot destroy feasibility. No finite-menu
assumption or efficiency guarantee is needed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and observed bits, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes Boolean queries
and terminal verdicts. Proved here. -/
theorem criterion {I X : Type*} (ask : I → X → Bool) (v : X → Bool) (S : Finset X) :
    (Fits ask v S ↔ ¬∃ U ⊆ S,Core ask v U) ∧
    (Fits ask v S → ∃ (s : List (I × Bool)) (d : Bool),s.length≤S.card ∧
      ∀ x ∈ S,eval ask d s x=v x) ∧
    ∀ i b,(∃ x ∈ S,ask i x=true) → (∀ x ∈ S,ask i x=true → v x=b) →
      (Fits ask v S ↔ Fits ask v (S.filter (fun x => ask i x=false))) := by
  classical
  have mono {U T : Finset X} (h : U ⊆ T) (f : Fits ask v T) : Fits ask v U := by
    obtain ⟨s,d,ok⟩ := f; exact ⟨s,d,fun x m => ok x (h m)⟩
  have impossible (U : Finset X) (h : Core ask v U) : ¬Fits ask v U := by
    rintro ⟨s,d,ok⟩; induction s with
    | nil => exact h.1 ⟨d,fun x m => (ok x m).symm⟩
    | cons p s ih =>
      obtain ⟨i,b⟩ := p; by_cases hit : ∃ x ∈ U,ask i x=true
      · apply h.2 i b hit; intro x m e; simpa [eval,e] using (ok x m).symm
      · apply ih; intro x m; have no : ask i x=false := by cases e : ask i x <;> grind
        simpa [eval,no] using ok x m
  have prepend (U : Finset X) (i : I) (b : Bool) (same : ∀ x ∈ U,ask i x=true → v x=b)
      (s : List (I × Bool)) (d : Bool)
      (ok : ∀ x ∈ U.filter (fun x => ask i x=false),eval ask d s x=v x) :
      ∀ x ∈ U,eval ask d ((i,b)::s) x=v x := by
    intro x m; cases e : ask i x
    · simpa [eval,e] using ok x (mem_filter.mpr ⟨m,e⟩)
    · simp [eval,e,same x m e]
  have build (U : Finset X) (no : ¬∃ T ⊆ U,Core ask v T) :
      ∃ (s : List (I × Bool)) (d : Bool),s.length≤U.card ∧ ∀ x ∈ U,eval ask d s x=v x := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      by_cases constant : ∃ b,∀ x ∈ U,v x=b
      · obtain ⟨d,ok⟩ := constant; exact ⟨[],d,by simp,fun x m => (ok x m).symm⟩
      · have guard : ∃ i b,(∃ x ∈ U,ask i x=true) ∧ ∀ x ∈ U,ask i x=true → v x=b := by
          by_contra! h; apply no; refine ⟨U,Subset.rfl,constant,?_⟩; intro i b g all
          obtain ⟨x,m,e,bad⟩ := h i b g; exact bad (all x m e)
        obtain ⟨i,b,g,same⟩ := guard; let T := U.filter fun x => ask i x=false
        have lt : T ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,by
          obtain ⟨x,m,h⟩ := g; intro eq; have inT : x ∈ T := eq ▸ m
          have := (mem_filter.mp inT).2; grind⟩
        obtain ⟨s,d,small,ok⟩ := ih T lt (fun ⟨V,sub,h⟩ => no ⟨V,sub.trans (filter_subset ..),h⟩)
        exact ⟨(i,b)::s,d,by have := card_lt_card lt; simp; omega,prepend U i b same s d ok⟩
  have dir (fit : Fits ask v S) : ¬∃ U ⊆ S,Core ask v U :=
    fun ⟨U,sub,h⟩ => impossible U h (mono sub fit)
  refine ⟨⟨dir,fun no => by obtain ⟨s,d,_,ok⟩ := build S no; exact ⟨s,d,ok⟩⟩,
    fun fit => build S (dir fit),?_⟩
  intro i b _ same; refine ⟨mono (filter_subset ..),?_⟩
  rintro ⟨s,d,ok⟩; exact ⟨(i,b)::s,d,prepend S i b same s d ok⟩

end PeelList
