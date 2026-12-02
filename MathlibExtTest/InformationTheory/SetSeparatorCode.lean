/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.SetSeparatorCode
import Mathlib.Data.Fintype.EquivFin

open MathlibExt.InformationTheory

/-- Test the two separator requirements separately, including an unconstrained element. -/
example : IsSeparatingSet ({false} : Set Bool) {true} {false} := by
  simp [IsSeparatingSet]

example : ¬ IsSeparatingSet ({false} : Set Bool) {true} ∅ := by
  simp [IsSeparatingSet]

example : ¬ IsSeparatingSet ({false} : Set Bool) {true} Set.univ := by
  simp [IsSeparatingSet]

example : IsSeparatingSet (∅ : Set Bool) ∅ Set.univ := by
  simp [IsSeparatingSet]

private abbrev OnePointPair := {p : Finset (Fin 1) × Finset (Fin 1) // Disjoint p.1 p.2}

private def requireZero : OnePointPair := ⟨({0}, ∅), by decide⟩

private def forbidZero : OnePointPair := ⟨(∅, {0}), by decide⟩

private def emptyPair : OnePointPair := ⟨(∅, ∅), by decide⟩

/-- Encode membership in the required set of a singleton universe. The word for `false` can
 be varied to test both prefix-free and non-prefix-free codes. -/
private def singletonCode (reject : List Bool) (hreject : reject.headD false = false) :
    SetSeparatorCode (Fin 1) where
  enc p := if 0 ∈ p.val.1 then [true] else reject
  sep w _ := w.headD false
  correct p := by
    refine ⟨?_, Set.disjoint_left.mpr ?_⟩
    · intro x hx
      have hx0 : x = 0 := Subsingleton.elim _ _
      subst x
      have h : 0 ∈ p.val.1 := hx
      simp [h]
    · intro x hx hb
      have hx0 : x = 0 := Subsingleton.elim _ _
      subst x
      have hb' : 0 ∈ p.val.2 := hb
      have h : 0 ∉ p.val.1 := fun ha => Finset.disjoint_left.mp p.property ha hb'
      change (if 0 ∈ p.val.1 then [true] else reject).headD false = true at hx
      simp only [ite_eq_right h, hreject, Bool.false_eq_true] at hx

private def oneBitCode : SetSeparatorCode (Fin 1) := singletonCode [false] rfl

example : oneBitCode.sep (oneBitCode.enc requireZero) 0 = true := by decide

example : oneBitCode.sep (oneBitCode.enc forbidZero) 0 = false := by decide

/-- Distinct, compatible input pairs can emit the very same word. -/
example : emptyPair ≠ forbidZero ∧ oneBitCode.enc emptyPair = oneBitCode.enc forbidZero := by
  exact ⟨by decide, by decide⟩

/-- Compute the emitted word lengths directly: both branches have length one. -/
example : oneBitCode.IsPrefixFree := by
  have hlen (p : OnePointPair) : (oneBitCode.enc p).length = 1 := by
    change (if 0 ∈ p.val.1 then [true] else [false]).length = 1
    split <;> rfl
  intro u v hne hprefix
  obtain ⟨p, hp⟩ := u.property
  obtain ⟨q, hq⟩ := v.property
  apply hne (Subtype.ext (hprefix.eq_of_length ?_))
  change u.val.length = v.val.length
  rw [← hp, ← hq, hlen p, hlen q]

/-- Shortening the reject word to `[]` gives two distinct prefix-related emitted words. -/
example : ¬ (singletonCode [] rfl).IsPrefixFree := by
  intro h
  let u : Set.range (singletonCode [] rfl).enc := ⟨[], ⟨forbidZero, by decide⟩⟩
  let v : Set.range (singletonCode [] rfl).enc := ⟨[true], ⟨requireZero, by decide⟩⟩
  exact h (show u ≠ v from fun huv => (by decide : ([] : List Bool) ≠ [true])
    (congrArg Subtype.val huv)) List.nil_prefix

private def emptyCode : SetSeparatorCode (Fin 0) where
  enc _ := []
  sep _ x := x.elim0
  correct _ := ⟨fun x _ => x.elim0, Set.disjoint_left.mpr fun {x} _ => x.elim0⟩

/-- The empty universe has an input consisting of two empty sets. The empty word can be its
 only emitted word, and the resulting code is prefix-free. -/
example : Set.range emptyCode.enc = {[]} ∧ emptyCode.IsPrefixFree := by
  have hw : Set.range emptyCode.enc = {[]} := by
    ext w
    constructor
    · rintro ⟨p, rfl⟩
      rfl
    · intro hw
      have : w = [] := hw
      exact ⟨⟨(∅, ∅), by decide⟩, this.symm⟩
  refine ⟨hw, ?_⟩
  intro u v hne _
  have hu : u.val ∈ ({[]} : Set (List Bool)) := hw ▸ u.property
  have hv : v.val ∈ ({[]} : Set (List Bool)) := hw ▸ v.property
  exact hne (Subtype.ext ((Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm))

/-- Client: the public correctness field certifies a concrete separating set. -/
example : IsSeparatingSet (({0} : Finset (Fin 1)) : Set (Fin 1)) ∅
    {x | oneBitCode.sep (oneBitCode.enc requireZero) x = true} := by
  simpa [requireZero] using oneBitCode.correct requireZero

/-- Client: the existing prefix-code API compares words in a set-separator encoder's image. -/
example {U : Type*} [Finite U] {code : SetSeparatorCode U} (h : code.IsPrefixFree)
    {u v : Set.range code.enc} (hp : u.val <+: v.val) : u = v :=
  IsPrefixFree.eq_of_isPrefix h hp
