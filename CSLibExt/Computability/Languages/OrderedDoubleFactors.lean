/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Language
import Mathlib.Tactic

/-! # A regular expression for ordered pairs of equal bits -/

@[expose] public section
namespace OrderedDoubles
open scoped Computability

private def zeros (w : List Bool) := ∃ u v : List Bool, w = u ++ false::false::v
private def bad (w : List Bool) := ∃ u v z : List Bool, w = u ++ true::true::(v ++ false::false::z)
private theorem zcons (a : Bool) (w : List Bool) :
    zeros (a::w) ↔ (a = false ∧ w.head? = some false) ∨ zeros w := by
  constructor
  · rintro ⟨u,v,e⟩; cases u with
    | nil => cases e; exact .inl ⟨rfl,rfl⟩
    | cons b u => exact .inr ⟨u,v,(List.cons.inj e).2⟩
  · rintro (⟨rfl,e⟩|⟨u,v,rfl⟩)
    · cases w with | nil => contradiction | cons b w => cases e; exact ⟨[],w,rfl⟩
    · exact ⟨a::u,v,rfl⟩
private theorem bcons (a : Bool) (w : List Bool) :
    bad (a::w) ↔ (a = true ∧ ∃ t, w = true::t ∧ zeros t) ∨ bad w := by
  constructor
  · rintro ⟨u,v,z,e⟩; cases u with
    | nil => cases e; exact .inl ⟨rfl,_,rfl,v,z,rfl⟩
    | cons b u => exact .inr ⟨u,v,z,(List.cons.inj e).2⟩
  · rintro (⟨rfl,t,rfl,v,z,rfl⟩|⟨u,v,z,rfl⟩)
    · exact ⟨[],v,z,rfl⟩
    · exact ⟨a::u,v,z,rfl⟩
private theorem bad_zero {w} (h : bad w) : zeros w := by
  obtain ⟨u,v,z,rfl⟩ := h; exact ⟨u ++ true::true::v,z,by simp [List.append_assoc]⟩
private theorem vanish (w : List Bool) : bad (true::true::w) ↔ zeros w := by
  constructor
  · intro h; have z := bad_zero h
    simpa [zcons] using z
  · rintro ⟨v,z,e⟩; exact ⟨[],v,z,by simp [e]⟩

private def chunks (b : Bool) : Language Bool := {[b],[!b,b]}
private def endBit (b : Bool) : Language Bool := {[],[!b]}
private def rest (b : Bool) : Language Bool := (chunks b)∗ * endBit b

private theorem unroll (b : Bool) (E : Language Bool) (w : List Bool) :
    w ∈ (chunks b)∗ * E ↔ w ∈ E ∨
      (∃ v ∈ (chunks b)∗ * E, w = b::v) ∨ (∃ v ∈ (chunks b)∗ * E, w = (!b)::b::v) := by
  let L := chunks b
  have eq : L∗ * E = E + L * (L∗ * E) := by
    calc L∗ * E = (1 + L * L∗) * E :=
           congrArg (· * E) (Language.one_add_self_mul_kstar_eq_kstar L).symm
         _ = _ := by rw [add_mul,one_mul,mul_assoc]
  change w ∈ L∗ * E ↔ _; conv_lhs => rw [eq]
  constructor
  · rintro (h|⟨u,hu,v,hv,rfl⟩); · exact Or.inl h
    rcases (show u = [b] ∨ u = [!b,b] from hu) with rfl|rfl
    · exact .inr (.inl ⟨v,hv,rfl⟩)
    · exact .inr (.inr ⟨v,hv,rfl⟩)
  · rintro (h|⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨[b],Or.inl rfl,v,hv,rfl⟩
    · exact Or.inr ⟨[!b,b],Or.inr rfl,v,hv,rfl⟩

private theorem rightHalf (w : List Bool) : w ∈ rest true ↔ ¬zeros w := by
  rw [rest,unroll]; change (w = [] ∨ w = [false]) ∨ _ ↔ _
  cases w with
  | nil => simp [zeros]
  | cons a w => cases a with
    | true => simp [zcons,←rightHalf w,rest]
    | false => cases w with
      | nil => rw [zcons]; simp [zeros]
      | cons a w => cases a <;> simp [zcons,←rightHalf w,rest]
termination_by w.length

/-- **The ordered-double expression.**
Take any number of blocks 0 or 10. End there, append one final 1, or append 11 followed by
any number of blocks 1 or 01 and an optional final 0. In the last alternative the first 11
has fixed the cut; the remaining suffix cannot contain a double zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
Exercise 4(i), p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This expression is
supplied here for the language requested in the exercise. -/
@[no_expose] def expression : Language Bool := (chunks false)∗ *
  (endBit false + ({[true,true]} : Language Bool) * rest true)

/-- **The expression matches exactly when no 11 precedes a later 00.**
A violating factorization may have empty surrounding pieces and no gap between the two
doubles. If either kind of double never occurs, the condition holds vacuously.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
Exercise 4(i), p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The proof derives
the expression by cutting at the first double one. -/
theorem accepts_iff (w : List Bool) : w ∈ expression ↔
    ¬∃ u v z : List Bool, w = u ++ true::true::(v ++ false::false::z) := by
  change _ ↔ ¬bad w
  have eq : w ∈ expression ↔ ((w = [] ∨ w = [true]) ∨ ∃ v ∈ rest true, w = true::true::v) ∨
      (∃ v ∈ expression, w = false::v) ∨ (∃ v ∈ expression, w = true::false::v) := by
    conv_lhs => rw [expression,unroll]
    apply or_congr _ Iff.rfl
    change ((w = [] ∨ w = [true]) ∨ w ∈ ({[true,true]} : Language Bool) * rest true) ↔ _
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨u,hu,v,hv,rfl⟩; have e : u = [true,true] := hu; subst u; exact ⟨v,hv,rfl⟩
    · rintro ⟨v,hv,rfl⟩; exact ⟨[true,true],rfl,v,hv,rfl⟩
  rw [eq]; cases w with
  | nil => simp [bad]
  | cons a w => cases a with
    | false => simpa [bcons] using (show w ∈ expression ↔ ¬bad w from accepts_iff w)
    | true => cases w with
      | nil => rw [bcons]; simp [bad]
      | cons b w => cases b with
        | false => simpa [bcons] using (show w ∈ expression ↔ ¬bad w from accepts_iff w)
        | true => simp [vanish,rightHalf]
termination_by w.length

end OrderedDoubles
