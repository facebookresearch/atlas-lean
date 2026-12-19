/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.SymbolicProtocols.MultisetRewriting

/-! # Abstract multiset rewriting fixtures -/

open Cslib.MultisetRewriting

namespace Cslib.MultisetRewritingTests

private def sig : Signature where
  Sorts := Unit
  Fn := Empty
  Pred := Unit
  fnArity := Empty.elim
  fnArg f := f.elim
  fnResult := Empty.elim
  predArity _ := 1
  predArg _ _ := ()

private def atom {V : sig.Sorts → Type} (t : Term sig V ()) : Atom sig V :=
  ⟨(), fun _ => t⟩

private def fact (k : ℕ) : Atom sig (fun _ => Empty) :=
  atom (Term.name (S := sig) () k)

private theorem fact_injective : Function.Injective fact := by
  intro k l h
  have hArgs := congrArg (fun a : Atom sig (fun _ => Empty) =>
    (show GroundTerm sig () from a.args ⟨0, (show 0 < 1 from Nat.zero_lt_one)⟩)) h
  change Term.name (S := sig) (V := fun _ => Empty) () k =
    Term.name (S := sig) (V := fun _ => Empty) () l at hArgs
  cases hArgs
  rfl

private def freshVar : Variables (S := sig) [()] () := ⟨0, rfl⟩

private def birth : Rule sig where
  universals := []
  existentials := [()]
  left := 0
  right := {atom (.var (.inr freshVar))}

private def birthTheory : Theory sig := ⟨{birth}⟩

private def birthInstance (k : ℕ) : InstanceOf birth where
  ground _ v := Fin.elim0 v.val
  fresh _ _ := k
  fresh_injective s := by
    intro x y _
    apply Subtype.ext
    exact @Subsingleton.elim (Fin 1) inferInstance x.val y.val

private theorem birth_conclusions (a : InstanceOf birth) :
    a.conclusions = {fact (a.fresh () freshVar)} := by
  simp only [InstanceOf.conclusions, birth, Multiset.map_singleton, Atom.subst]
  rfl

private theorem birth_fresh (k : ℕ) : (birthInstance k).introduced = {(((), k) : Unit × ℕ)} := by
  ext c
  obtain ⟨s, m⟩ := c
  cases s
  change (∃ _ : Variables (S := sig) [()] (), k = m) ↔ ((), m) ∈ ({((), k)} : Set (Unit × ℕ))
  simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and]
  exact ⟨fun h => h.choose_spec.symm, fun h => ⟨freshVar, h.symm⟩⟩

private theorem birth_ruleNames : birthTheory.ruleNames = ∅ := by
  ext c
  refine ⟨?_, False.elim⟩
  rintro ⟨r, hr, h⟩
  have hr' : r = birth := hr
  subst r
  rcases h with h | h
  · obtain ⟨p, hmem, _⟩ := h
    exact (Multiset.notMem_zero p hmem).elim
  · obtain ⟨p, hp, i, hi⟩ := h
    have hp' : p = atom (.var (.inr freshVar)) := Multiset.mem_singleton.mp hp
    subst p
    cases hi

private theorem noSubstitutionNames (a : InstanceOf birth) : a.substitutionNames = ∅ := by
  ext c
  refine ⟨?_, False.elim⟩
  rintro ⟨_, v, _⟩
  exact Fin.elim0 v.val

-- A new name is allowed in the empty history.
example : ∃ used', birthTheory.Step ∅ 0 used' ({fact 7} : State sig) := by
  let a := birthInstance 7
  refine ⟨_, birth, rfl, a, 0, ?_, ?_, ?_, rfl⟩
  · simp only [InstanceOf.premises, birth, Multiset.map_zero, Multiset.add_zero]
  · rw [Multiset.add_zero, birth_conclusions]
    rfl
  · intro c hc
    rw [birth_ruleNames, noSubstitutionNames a]
    refine ⟨id, id, ?_, id⟩
    rintro ⟨p, hp, _⟩
    simp at hp

-- The same name cannot be allocated after it was used, even when the state is empty again.
example : ¬ ∃ used', birthTheory.Step {(((), 7) : Unit × ℕ)} 0 used'
    ({fact 7} : State sig) := by
  rintro ⟨used', r, hr, a, frame, hBefore, hAfter, hFresh, _⟩
  have hr' : r = birth := hr
  subst r
  have hf : frame = 0 := by
    simpa only [InstanceOf.premises, birth, Multiset.map_zero, Multiset.zero_add] using hBefore.symm
  subst frame
  rw [Multiset.add_zero, birth_conclusions] at hAfter
  have hK : a.fresh () freshVar = 7 :=
    (fact_injective (Multiset.singleton_inj.mp hAfter)).symm
  have hmem : (((), 7) : Unit × ℕ) ∈ a.introduced := ⟨freshVar, hK⟩
  exact (hFresh _ hmem).1 rfl

private def consumeTwo : Rule sig where
  universals := []
  existentials := []
  left := {atom (Term.name (S := sig) () 4)} + {atom (Term.name (S := sig) () 4)}
  right := 0

private def consumeTheory : Theory sig := ⟨{consumeTwo}⟩

private def consumeInstance : InstanceOf consumeTwo where
  ground _ v := Fin.elim0 v.val
  fresh _ v := Fin.elim0 v.val
  fresh_injective _ := fun x _ _ => Fin.elim0 x.val

-- With both copies present, the rule consumes exactly those copies and retains the frame
-- and the older history, including a name absent from both states.
example : ∃ used',
    consumeTheory.Step {(((), 7) : Unit × ℕ)} (({fact 4} + {fact 4}) + {fact 5}) used'
      ({fact 5} : State sig) ∧ (((), 7) : Unit × ℕ) ∈ used' := by
  let used' : Set (Unit × ℕ) := {(((), 7) : Unit × ℕ)} ∪ consumeInstance.introduced ∪
    consumeInstance.substitutionNames ∪ {c | mentionsName c ({fact 5} : State sig)}
  refine ⟨used', ⟨consumeTwo, rfl, consumeInstance, {fact 5}, ?_, ?_, ?_, rfl⟩, ?_⟩
  · simp only [InstanceOf.premises, consumeTwo, Multiset.map_add, Multiset.map_singleton,
      Atom.subst, atom, fact, Term.subst]
    rfl
  · simp only [InstanceOf.conclusions, consumeTwo, Multiset.map_zero, Multiset.zero_add]
  · rintro c ⟨v, _⟩
    exact Fin.elim0 v.val
  · exact Or.inl (Or.inl (Or.inl rfl))

-- One copy cannot pay for two identical premises. A set-based rule test would miss this.
example : ¬ ∃ used', consumeTheory.Step ∅ ({fact 4} : State sig) used' 0 := by
  rintro ⟨used', r, hr, a, frame, hBefore, _, _, _⟩
  have hr' : r = consumeTwo := hr
  subst r
  have hCount := congrArg Multiset.card hBefore
  simp only [InstanceOf.premises, Multiset.card_add, Multiset.card_map,
    consumeTwo, Multiset.card_singleton] at hCount
  omega

-- An empty continuation is legal and starts with the names of its initial state.
example (s : State sig) : birthTheory.IsTrace s [] := .nil _ _

section Multiplicities

private abbrev TwoVars := Variables (S := sig) [(), ()] ()

private def var0 : TwoVars := ⟨0, rfl⟩
private def var1 : TwoVars := ⟨1, rfl⟩

private def rightAtom (v : TwoVars) :
    Atom sig (fun s => Variables [(), ()] s ⊕ Variables [] s) :=
  atom (.var (.inl v))

private def unaryRule (v : Option TwoVars) : Rule sig where
  universals := [(), ()]
  existentials := []
  left := {atom (.var var0)}
  right := v.elim 0 (fun u => {rightAtom u})

private theorem unaryRule_left (v : Option TwoVars) :
    (unaryRule v).leftInContext = {rightAtom var0} := by
  simp only [unaryRule, Rule.leftInContext, Multiset.map_singleton]
  rfl

private theorem rightAtom_ne : rightAtom var0 ≠ rightAtom var1 := by
  intro h
  have e := congrArg (fun a : Atom sig (fun s => Variables [(), ()] s ⊕ Variables [] s) =>
    (show Term sig (fun s => Variables [(), ()] s ⊕ Variables [] s) () from
      a.args ⟨0, (show 0 < 1 from Nat.zero_lt_one)⟩)) h
  change Term.var (S := sig) (V := fun s => Variables [(), ()] s ⊕ Variables [] s)
    (s := ()) (Sum.inl var0) = Term.var (S := sig)
      (V := fun s => Variables [(), ()] s ⊕ Variables [] s) (s := ()) (Sum.inl var1) at e
  cases e

-- The distinct syntactic variables make P(x) → P(y) both create and consume.
private theorem moves_creates : (unaryRule (some var1)).Creates () := by
  classical
  refine ⟨rightAtom var1, rfl, ?_⟩
  rw [unaryRule_left]
  change Multiset.count (rightAtom var1) {rightAtom var0} <
    Multiset.count (rightAtom var1) {rightAtom var1}
  simp only [Multiset.count_singleton, rightAtom_ne.symm, ite_false, ite_true, Nat.zero_lt_one]

private theorem moves_consumes : (unaryRule (some var1)).Consumes () := by
  classical
  refine ⟨rightAtom var0, rfl, ?_⟩
  rw [unaryRule_left]
  change Multiset.count (rightAtom var0) {rightAtom var1} <
    Multiset.count (rightAtom var0) {rightAtom var0}
  simp only [Multiset.count_singleton, rightAtom_ne, ite_false, ite_true, Nat.zero_lt_one]

example : (unaryRule (some var1)).Consumes () ∧
    ¬ (unaryRule (some var1)).Preserves () ∧
    (Theory.mk ({unaryRule (some var1)} : Set (Rule sig))).Persistent () := by
  refine ⟨moves_consumes, ?_, ?_⟩
  · intro he
    rcases moves_consumes with ⟨a, ha, hlt⟩
    exact (Nat.ne_of_lt hlt) (he a ha).symm
  · intro r hr _
    have hr' : r = unaryRule (some var1) := hr
    subst r
    exact Or.inl moves_creates

example : (unaryRule (some var0)).Preserves () ∧ ¬ (unaryRule (some var0)).Creates () := by
  classical
  have hcounts : ∀ a, (unaryRule (some var0)).leftInContext.count a =
      (unaryRule (some var0)).right.count a := by
    intro a
    rw [unaryRule_left]
    rfl
  exact ⟨fun a _ => hcounts a, fun ⟨a, _, hlt⟩ => (Nat.ne_of_lt hlt) (hcounts a)⟩

example : ¬ (Theory.mk ({unaryRule none} : Set (Rule sig))).Persistent () := by
  classical
  intro h
  have hl : (rightAtom var0) ∈ (unaryRule none).leftInContext := by
    rw [unaryRule_left]
    exact Multiset.mem_singleton_self _
  rcases h (unaryRule none) rfl (Or.inl ⟨_, hl, rfl⟩) with ⟨a, _, hc⟩ | hp
  · change _ < Multiset.count a 0 at hc
    rw [Multiset.count_zero] at hc
    exact Nat.not_lt_zero _ hc
  · have h0 := hp (rightAtom var0) rfl
    rw [unaryRule_left] at h0
    change Multiset.count (rightAtom var0) {rightAtom var0} =
      Multiset.count (rightAtom var0) 0 at h0
    rw [Multiset.count_singleton_self, Multiset.count_zero] at h0
    exact Nat.one_ne_zero h0

end Multiplicities

section Substitution

private def unarySig : Signature where
  Sorts := Unit
  Fn := Unit
  Pred := Unit
  fnArity _ := 1
  fnArg _ _ := ()
  fnResult _ := ()
  predArity _ := 1
  predArg _ _ := ()

private def unaryAtom {V : unarySig.Sorts → Type} (t : Term unarySig V ()) : Atom unarySig V :=
  ⟨(), fun _ => t⟩

private def wrap {V : unarySig.Sorts → Type} (t : Term unarySig V ()) : Term unarySig V () :=
  Term.app (S := unarySig) () (fun _ => t)

private def onlyVar : Variables (S := unarySig) [()] () := ⟨0, rfl⟩

private def wrapRule : Rule unarySig where
  universals := [()]
  existentials := []
  left := {unaryAtom (.var onlyVar)}
  right := {unaryAtom (wrap (.var (.inl onlyVar)))}

private def wrapInstance : InstanceOf wrapRule where
  ground s _ := Term.name (S := unarySig) s 9
  fresh _ v := Fin.elim0 v.val
  fresh_injective _ := fun x _ _ => Fin.elim0 x.val

-- The same nonconstant right-hand context uses the universal substitution from the premise.
example : wrapInstance.premises = {unaryAtom (Term.name (S := unarySig) () 9)} ∧
    wrapInstance.conclusions = {unaryAtom (wrap (Term.name (S := unarySig) () 9))} := by
  constructor
  · simp only [InstanceOf.premises, wrapRule, Multiset.map_singleton]
    rfl
  · simp only [InstanceOf.conclusions, wrapRule, Multiset.map_singleton]
    rfl

end Substitution

section Sorts

private def twoSortSig : Signature where
  Sorts := Bool
  Fn := Empty
  Pred := Empty
  fnArity := Empty.elim
  fnArg f := f.elim
  fnResult := Empty.elim
  predArity := Empty.elim
  predArg p := p.elim

private def typedNamesRule : Rule twoSortSig where
  universals := []
  existentials := [false, false, true]
  left := 0
  right := 0

private def typedNames : InstanceOf typedNamesRule where
  ground _ v := Fin.elim0 v.val
  fresh s v := v.val.val + (if (show Bool from s) then 1 else 2)
  fresh_injective s := by
    intro x y h
    apply Subtype.ext
    apply Fin.ext
    exact Nat.add_right_cancel h

private def falseVar0 : Variables (S := twoSortSig) typedNamesRule.existentials false :=
  ⟨⟨0, (show 0 < 3 from by decide)⟩, rfl⟩

private def falseVar1 : Variables (S := twoSortSig) typedNamesRule.existentials false :=
  ⟨⟨1, (show 1 < 3 from by decide)⟩, rfl⟩

private def trueVar : Variables (S := twoSortSig) typedNamesRule.existentials true :=
  ⟨⟨2, (show 2 < 3 from by decide)⟩, rfl⟩

-- Equal numbers in different sorts are distinct names. In this fixture, false-sort names
-- are 2 and 3; the true-sort name is 3, and 2 is not allocated at the true sort.
example : ((false, 2) : Bool × ℕ) ∈ typedNames.introduced ∧
    ((false, 3) : Bool × ℕ) ∈ typedNames.introduced ∧
    ((true, 3) : Bool × ℕ) ∈ typedNames.introduced ∧
    ((true, 2) : Bool × ℕ) ∉ typedNames.introduced := by
  refine ⟨⟨falseVar0, rfl⟩, ⟨falseVar1, rfl⟩, ⟨trueVar, rfl⟩, ?_⟩
  rintro ⟨v, h⟩
  change v.val.val + 1 = 2 at h
  have hv : v.val = (1 : Fin 3) := Fin.ext (show v.val.val = 1 by omega)
  have hs := v.property
  change ([false, false, true] : List Bool).get v.val = true at hs
  rw [hv] at hs
  cases hs

example (a : InstanceOf typedNamesRule) :
    a.fresh false falseVar0 ≠ a.fresh false falseVar1 := by
  intro h
  have hv := congrArg (fun i : Variables typedNamesRule.existentials false => i.val.val)
    (a.fresh_injective false h)
  change (0 : ℕ) = 1 at hv
  exact Nat.zero_ne_one hv

end Sorts

section Traces

private def idleRule : Rule sig := ⟨[], [], 0, 0⟩
private def idleTheory : Theory sig := ⟨{idleRule}⟩
private def idleInstance : InstanceOf idleRule where
  ground _ v := Fin.elim0 v.val
  fresh _ v := Fin.elim0 v.val
  fresh_injective _ := fun x _ _ => Fin.elim0 x.val

private theorem noNamesInEmpty (c : sig.Sorts × ℕ) : ¬ mentionsName c (0 : State sig) := by
  rintro ⟨p, hp, _⟩
  exact Multiset.notMem_zero p hp

private theorem idleStep : idleTheory.Step ∅ 0 ∅ 0 := by
  refine ⟨idleRule, rfl, idleInstance, 0, ?_, ?_, ?_, ?_⟩
  · simp only [InstanceOf.premises, idleRule, Multiset.map_zero, Multiset.zero_add]
  · simp only [InstanceOf.conclusions, idleRule, Multiset.map_zero, Multiset.zero_add]
  · rintro c ⟨v, _⟩
    exact Fin.elim0 v.val
  · ext c
    refine ⟨False.elim, ?_⟩
    rintro (((h | ⟨v, _⟩) | ⟨_, w, _⟩) | h)
    · exact h
    · exact Fin.elim0 v.val
    · exact Fin.elim0 w.val
    · exact noNamesInEmpty c h

private theorem initialNames : {c | mentionsName c (0 : State sig)} = ∅ := by
  ext c
  exact ⟨fun h => noNamesInEmpty c h, False.elim⟩

example : idleTheory.IsTrace 0 [0] := by
  change idleTheory.Follows {c | mentionsName c (0 : State sig)} 0 [0]
  rw [initialNames]
  exact .cons idleStep (.nil _ _)

example : idleTheory.IsInfiniteTrace (fun _ => 0) := by
  exact ⟨fun _ => ∅, initialNames.symm, fun _ => idleStep⟩

example : ¬ (Theory.mk (∅ : Set (Rule sig))).IsInfiniteTrace (fun _ => 0) := by
  rintro ⟨_, _, h⟩
  obtain ⟨_, hr, _⟩ := h 0
  exact hr

end Traces

end Cslib.MultisetRewritingTests
