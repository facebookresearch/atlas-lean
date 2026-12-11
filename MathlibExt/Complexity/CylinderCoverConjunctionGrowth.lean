/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Combinatorics

/-- **Conjunction powers defeat a fixed number of forehead cylinder intersections.**
Let $g$ be a Boolean predicate on tuples of $k$ players' inputs from a finite alphabet.
Suppose some rejected tuple has the following property: for each player there is an accepted
tuple agreeing with it on every other player's input. For every finite cover index set
there is a finite set of copy positions such that the conjunction of $g$ across the copies
cannot be covered exactly by that many cylinder intersections. Each such intersection
requires one local predicate per player to hold, and that predicate sees all positions of
the other players but none of that player's inputs. Covers need not be disjoint.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 4, Theorem 4.5, pp. 56–57, and Exercise 4.2, p. 60.
This proves the monochromatic-line obstruction for accepting covers; it gives no explicit
bound on the number of positions. -/
theorem cylinder_cover_conjunction_growth {k : ℕ} {V : Type*} [Finite V] (g : (Fin k → V) → Bool)
    (z : Fin k → V) (no : g z = false)
    (views : ∀ i, ∃ a, g a = true ∧ ∀ j, j ≠ i → a j = z j) (C : Type*) [Finite C] :
    ∃ (I : Type) (_ : Fintype I), ¬∃ P : C → (i : Fin k) → (I → {j : Fin k // j ≠ i} → V) → Prop,
      ∀ x : I → Fin k → V, (∀ l, g (x l) = true) ↔ ∃ c, ∀ i, P c i (fun l j => x l j.val) := by
  classical
  let A := {a : Fin k → V // g a = true}
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype A := inferInstanceAs (Fintype {a : Fin k → V // g a = true})
  obtain ⟨I,fin,line⟩ := Line.exists_mono_in_high_dimension A C
  refine ⟨I,fin,?_⟩; rintro ⟨P,cover⟩
  have color (w : I → A) := (cover (fun l => (w l).val)).mp (fun l => (w l).property)
  choose paint valid using color
  obtain ⟨L,c,same⟩ := line paint
  let x (l : I) : Fin k → V := (L.idxFun l).elim z Subtype.val
  have accepts : ∀ l, g (x l) = true := (cover x).mpr ⟨c,by
    intro i; obtain ⟨a,ok,eq⟩ := views i
    let v : A := ⟨a,ok⟩
    have matchViews : (fun l (j : {j : Fin k // j ≠ i}) => (L v l).val j.val) =
        (fun l j => x l j.val) := by
      funext l j; cases h : L.idxFun l with
      | none => simpa [x,Line.coe_apply,h,v] using eq j j.property
      | some b => simp [x,Line.coe_apply,h]
    simpa only [same v,matchViews] using valid (L v) i⟩
  obtain ⟨l,live⟩ := L.proper
  simpa [x,live,no] using accepts l

end MathlibExt.Computability.CommunicationComplexity
