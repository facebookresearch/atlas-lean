/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.FeatherweightJava.CastSafety
import CSLibExtTest.Languages.FeatherweightJava.SoundnessTests
import Batteries.Tactic.Lint

/-!
# Tests for full reduction and cast safety

The two reductions from the same projection below are distinct: one discards a failed cast,
the other steps a later argument despite that failure. The same expression has no
call-by-value step. Other checks exercise nested redex lookup and both normal-form outcomes.
-/

namespace Cslib.FeatherweightJava.Tests

/-- Project the second field of a pair whose first argument is a failed cast and whose second
argument is a successful upcast.

Sources: test instance of Igarashi, Pierce and Wadler (2001), Figs. 2–3. -/
private abbrev chooseSecond : Expr :=
  .fld (.new classPair (.cons badCast (.cons (.cast classA newB) .nil))) sndF

private theorem chooseSecond_typed : Typing pairTable (fun _ => none) chooseSecond Object :=
  .field (.new fields_pair
    (.cons badCast_typing (subtype_B_A.trans subtype_A_Object)
      (.cons upCast_typing subtype_A_Object .nil))) fields_pair (by decide)

example : FullStep pairTable chooseSecond (.cast classA newB) ∧
    FullStep pairTable chooseSecond (.fld (.new classPair (.cons badCast (.cons newB .nil))) sndF) ∧
    (.cast classA newB : Expr) ≠ .fld (.new classPair (.cons badCast (.cons newB .nil))) sndF ∧
    Relation.Normal (Step pairTable) chooseSecond := by
  refine ⟨.proj fields_pair (by decide), .fldCongr (.newArgs (.tail (.head (.cast subtype_B_A)))),
    by decide, ?_⟩
  rintro ⟨_, hs⟩
  exact (CastStuck.fldCongr (.newArgs (.head badCast_castStuck))).not_step hs

example : HasFailedCast pairTable chooseSecond :=
  ⟨classA, classB, .nil, .fld (.newArg List.mem_cons_self .root), not_subtype_A_B⟩

example : ∃ A, Typing pairTable (fun _ => none) newB A ∧ Subtype pairTable A Object := by
  have project : FullStep pairTable chooseSecond (.cast classA newB) :=
    .proj fields_pair (by decide)
  have run : Relation.ReflTransGen (FullStep pairTable) chooseSecond newB :=
    (Relation.ReflTransGen.single project).tail (FullStep.cast subtype_B_A)
  have normal : Relation.Normal (FullStep pairTable) newB := by
    rintro ⟨_, h⟩
    cases h with | newArgs h => cases h
  rcases chooseSecond_typed.fullSoundness pairTable_valid run normal with ⟨_, ht⟩ | hf
  · exact ht
  · obtain ⟨_, _, _, h, _⟩ := hf
    cases h with | newArg hm _ => cases hm

example : Relation.Normal (FullStep pairTable) badCast ∧ HasFailedCast pairTable badCast := by
  refine ⟨?_, classA, classB, .nil, .root, not_subtype_A_B⟩
  rintro ⟨_, h⟩
  cases h with
  | cast hs => exact not_subtype_A_B hs
  | castCongr h => cases h with | newArgs h => cases h

example {ct : ClassTable} {Γ : Ctx} {e : Expr} {C K : CName} {es ds : Expr.Args} {m : MName}
    (h : Typing ct Γ (.new C (.cons e (.cons (.invk (.new K es) m ds) .nil))) C) :
    ∃ xs body, mbody ct m K = some (xs, body) ∧ xs.length = ds.length :=
  h.fullProgress.2 (.newArg (List.mem_cons_of_mem _ List.mem_cons_self) .root)

private theorem pair_methods_upcasts (cd : ClassDecl) (hc : cd ∈ pairTable)
    (p : MName × MethodDecl) (hp : p ∈ cd.methods) :
    UpcastsOnly pairTable (contextOf cd.name p.2.params) p.2.body := by
  simp only [pairTable, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · cases hp
  · cases hp
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨trivial, trivial, trivial⟩
    · rcases List.mem_singleton.mp hp with rfl
      exact ⟨trivial, trivial, trivial⟩

private theorem upCast_safe : CastSafe pairTable (fun _ => none) (.cast classA newB) :=
  ⟨pairTable_valid, pair_methods_upcasts, ⟨_, upCast_typing⟩, trivial, _, typing_newB, subtype_B_A⟩

example : ¬ CastSafe pairTable (fun _ => none) badCast := fun h =>
  not_subtype_A_B (h.cast_progress .root)

-- Both casts are safe; first reduce the inner upcast, then the outer one.
example : Value newB := by
  have safe : CastSafe pairTable (fun _ => none) (.cast Object (.cast classA newB)) :=
    ⟨pairTable_valid, pair_methods_upcasts, ⟨_, .ucast upCast_typing subtype_A_Object⟩,
      upCast_safe.upcasts, _, upCast_typing, subtype_A_Object⟩
  apply safe.normalForm_value
    ((Relation.ReflTransGen.single (.castCongr (FullStep.cast subtype_B_A))).tail
      (.cast (subtype_B_A.trans subtype_A_Object)))
  rintro ⟨_, hs⟩
  cases hs with | newArgs ha => cases ha

example : FullStep pairTable (.invk pairAA setfstM (.cons badCast .nil))
    (.new classPair (.cons badCast (.cons (.fld pairAA sndF) .nil))) :=
  FullStep.invk (xs := [newfstV]) (body := .new classPair (.cons (.var newfstV)
    (.cons (.fld (.var thisVar) sndF) .nil))) (by decide) rfl

example {ct : ClassTable} {Γ : Ctx} {e d : Expr} (hs : FullStep ct e d)
    (h : CastSafe ct Γ e) : CastSafe ct Γ d := h.preservation hs

example {ct : ClassTable} {e d : Expr} (h : CastSafe ct (fun _ => none) e)
    (hs : Relation.ReflTransGen (FullStep ct) e d) (hn : Relation.Normal (FullStep ct) d) :
    Value d := h.normalForm_value hs hn

end Cslib.FeatherweightJava.Tests

#lint only unusedArguments in CSLibExt.Languages.FeatherweightJava.Structural
#lint only unusedArguments in CSLibExt.Languages.FeatherweightJava.FullReduction
#lint only unusedArguments in CSLibExt.Languages.FeatherweightJava.CastSafety

#print axioms Cslib.FeatherweightJava.FullStep.preservation
#print axioms Cslib.FeatherweightJava.Typing.fullProgress
#print axioms Cslib.FeatherweightJava.Typing.fullSoundness
#print axioms Cslib.FeatherweightJava.CastSafe.preservation
#print axioms Cslib.FeatherweightJava.CastSafe.cast_progress
#print axioms Cslib.FeatherweightJava.CastSafe.normalForm_value
