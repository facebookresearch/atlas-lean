/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Opposite-letter wrapping with a neutral third letter -/

@[expose] public section
namespace NeutralGrammar

/-- **The four production choices for the ternary language.**
Use none for the neutral digit zero, some true for one, and some false for two. A wrap
contains one charged symbol of each kind with a generated interior and a generated suffix.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 23, p. 14, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This encodes the recursive rules stated in the exercise. -/
inductive Generates : List (Option Bool) → Prop
  | nil : Generates []
  | neutral {x} : Generates x → Generates (none::x)
  | wrap (b : Bool) {x y} : Generates x → Generates y →
      Generates (some b :: (x ++ some (!b)::y))

private def bal (b : Bool) (w : List (Option Bool)) : Int :=
  (w.count (some b) : Int)-w.count (some (!b))
private theorem app (b : Bool) (u v : List (Option Bool)) : bal b (u++v)=bal b u+bal b v := by
  simp [bal]; ring
private theorem cons (b : Bool) (a : Option Bool) (u : List (Option Bool)) :
    bal b (a::u) = (if a=some b then 1 else if a=some (!b) then -1 else 0)+bal b u := by
  cases b <;> rcases a with _|x <;> first | (cases x <;> simp [bal] <;> omega) | simp [bal]

private theorem firstDown (b : Bool) (w : List (Option Bool)) (h : bal b w < 0) :
    ∃ u v, w=u++some (!b)::v ∧ bal b u=0 := by
  induction w using List.reverseRecOn with
  | nil => simp [bal] at h
  | append_singleton pre a ih =>
    by_cases early : bal b pre < 0
    · obtain ⟨u,v,rfl,z⟩ := ih early; exact ⟨u,v++[a],by simp [List.append_assoc],z⟩
    · rw [app,cons] at h
      have z : bal b []=0 := by simp [bal]
      by_cases e : a=some (!b)
      · subst a; refine ⟨pre,[],rfl,?_⟩; split_ifs at h <;> omega
      · split_ifs at h <;> omega

private theorem flip (s : List (Option Bool)) : bal false s = -bal true s := by simp [bal]
private theorem complete (s : List (Option Bool)) (z : bal true s = 0) : Generates s := by
  cases s with
  | nil => exact .nil
  | cons a s =>
    cases a with
    | none => exact .neutral (complete s (by simpa [cons] using z))
    | some b =>
      have localZero : bal b (some b::s)=0 := by cases b <;> simp_all [flip]
      have neg : bal b s < 0 := by simpa [cons] using (show bal b (some b::s)<1 by omega)
      obtain ⟨u,v,rfl,zu⟩ := firstDown b s neg
      have zv : bal b v=0 := by cases b <;> simp_all [cons,app]
      exact .wrap b (complete u (by cases b <;> simp_all [flip]))
        (complete v (by cases b <;> simp_all [flip]))
termination_by s.length
decreasing_by
  all_goals simp_all
  omega

/-- **The ternary grammar generates precisely the words with equally many charged letters.**
There is no restriction on the placement or number of zeros. After a charged first symbol,
take the first opposite symbol reached after an interior of balance zero; the suffix must
also have balance zero. Thus no equal-count counterexample to generation exists. Divisibility
of the digit sum by three alone is weaker, as witnessed by three copies of digit one.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 23, p. 14, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise gives the grammar and asks about counts and residues. The split proof settles the
equal-count characterization, including the incompatible counterexample request. -/
theorem characterize (w : List (Option Bool)) :
    (Generates w ↔ w.count (some true)=w.count (some false)) ∧
    (¬Generates [some true,some true,some true]) := by
  have sound {s} (h : Generates s) : bal true s=0 := by
    induction h with
    | nil => rfl
    | neutral _ ih => simpa [cons] using ih
    | wrap b _ _ ix iy => cases b <;> simp [cons,app,ix,iy]
  refine ⟨⟨fun h => by have := sound h; unfold bal at this; simp at this; omega,
    fun h => complete w (by simp [bal,h])⟩,?_⟩
  intro h; have z := sound h; norm_num [bal,List.count_cons] at z

end NeutralGrammar
