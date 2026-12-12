/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Positive-length common knowledge tests
-/
module

public import CSLibExt.Logics.Epistemic.CommonKnowledgePositive

/-!
# Positive-length common knowledge tests

Concrete models separating and relating the two common-knowledge conventions:
a one-world model with empty accessibility where the positive-length operator
holds vacuously on `False` while the zero-step one fails, an instance of the
empty-group computation on that model, and a two-world chain where a self-loop
makes both conventions agree.
A three-world non-transitive chain separates one-step knowledge from iteration.
-/

@[expose] public section

namespace Cslib.Epistemic.CommonKnowledgePositiveTests

open Cslib.Epistemic

/-- One-world model with empty accessibility. -/
def emptyAccess : Model Unit Unit Unit where
  rel := fun _ _ _ => False
  valuation := fun _ _ => False
  nonempty_world := ⟨()⟩

/-- Positive-length holds vacuously on `False`: there are no steps at all. -/
theorem pos_vacuous {G : Set Unit} :
    CommonPos emptyAccess G (fun _ => False) () := by
  intro v htrans
  induction htrans with
  | single hst =>
      obtain ⟨_, _, hrel⟩ := hst
      exact False.elim hrel
  | tail _ h2 _ =>
      obtain ⟨_, _, hrel⟩ := h2
      exact False.elim hrel

/-- Zero-step fails on `False`: the reflexive step demands `P` here. -/
theorem zero_fails {G : Set Unit} :
    ¬ CommonZero emptyAccess G (fun _ => False) () := by
  intro h
  exact h () Relation.ReflTransGen.refl

/-- Empty-group zero-step computation on the empty-access model. -/
theorem zero_empty_inst :
    ¬ CommonZero emptyAccess ∅ (fun _ => False) () := by
  intro h
  exact (commonZero_empty emptyAccess).mp h

/-- Two-world chain with a self-loop at `true`. -/
def chain : Model Bool Unit Unit where
  rel := fun _ a b => a = b ∨ (a = true ∧ b = false)
  valuation := fun _ _ => False
  nonempty_world := ⟨true⟩

/-- On the chain, both conventions agree at `true` via its self-loop. -/
theorem chain_agree :
    CommonPos chain {()} (fun w => w = true) true ↔
      CommonZero chain {()} (fun w => w = true) true :=
  commonPos_iff_commonZero_of_self chain ⟨(), rfl, Or.inl rfl⟩

/-- The agreed value is `False`: the chain step reaches `false`. -/
example : ¬ CommonPos chain {()} (fun w => w = true) true := by
  intro h
  have hstep : groupRel chain {()} true false := ⟨(), rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hfalse := h false (Relation.TransGen.single hstep)
  exact absurd hfalse (by decide)

/-- Same, for the zero-step side. -/
example : ¬ CommonZero chain {()} (fun w => w = true) true := by
  intro h
  have hstep : groupRel chain {()} true false := ⟨(), rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hfalse := h false (Relation.ReflTransGen.single hstep)
  exact absurd hfalse (by decide)

/-- Three-world chain with steps `0 → 1` and `1 → 2` only. -/
def chain3 : Model (Fin 3) Unit Unit where
  rel := fun _ a b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
  valuation := fun _ _ => False
  nonempty_world := ⟨0⟩

/-- One-step knowledge at `0` for `· ≠ 2`: the only successor is `1`. -/
theorem chain3_one_step_ne_two : ∀ v, chain3.rel () 0 v → v ≠ 2 := by
  intro v hrel
  rcases hrel with ⟨-, rfl⟩ | ⟨h01, -⟩
  · decide
  · exact absurd h01 (by decide)

/-- No positive-length knowledge at `0` for `· ≠ 2`: `2` is two steps away. -/
theorem chain3_not_pos_ne_two :
    ¬ CommonPos chain3 {()} (fun v => v ≠ 2) 0 := by
  intro h
  have h01 : groupRel chain3 {()} 0 1 := ⟨(), rfl, Or.inl ⟨rfl, rfl⟩⟩
  have h12 : groupRel chain3 {()} 1 2 := ⟨(), rfl, Or.inr ⟨rfl, rfl⟩⟩
  have htrans := (Relation.TransGen.single h01).tail h12
  exact h 2 htrans rfl

/-- No zero-step knowledge at `0` for `· ≠ 2` either. -/
theorem chain3_not_zero_ne_two :
    ¬ CommonZero chain3 {()} (fun v => v ≠ 2) 0 := by
  intro h
  have h01 : groupRel chain3 {()} 0 1 := ⟨(), rfl, Or.inl ⟨rfl, rfl⟩⟩
  have h12 : groupRel chain3 {()} 1 2 := ⟨(), rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hreach := (Relation.ReflTransGen.single h01).tail h12
  exact h 2 hreach rfl

/-- Positive-length knowledge at `0` for `· ≠ 0`: every successor avoids `0`. -/
theorem chain3_pos_ne_zero : CommonPos chain3 {()} (fun v => v ≠ 0) 0 := by
  intro v htrans
  induction htrans with
  | single hst =>
      obtain ⟨_, _, hrel⟩ := hst
      rcases hrel with ⟨-, rfl⟩ | ⟨h01, -⟩
      · decide
      · exact absurd h01 (by decide)
  | tail _ h2 ih =>
      obtain ⟨_, _, hrel⟩ := h2
      rcases hrel with ⟨hb0, -⟩ | ⟨-, rfl⟩
      · exact absurd hb0 ih
      · decide

/-- Zero-step knowledge at `0` for `· ≠ 0` fails: it demands `0 ≠ 0`. -/
theorem chain3_not_zero_ne_zero :
    ¬ CommonZero chain3 {()} (fun v => v ≠ 0) 0 := by
  intro h
  exact h 0 Relation.ReflTransGen.refl rfl

#print axioms sat_common_iff_commonZero
#print axioms commonZero_iff
#print axioms commonPos_iff_everybodyKnows_commonZero
#print axioms commonPos_unfold
#print axioms commonPos_greatest
#print axioms commonPos_empty
#print axioms commonZero_empty
#print axioms groupRel_singleton
#print axioms commonPos_singleton_groupRel
#print axioms commonPos_iff_commonZero_of_self
#print axioms sat_commonPos_iff
#print axioms commonPos_singleton_transitive
#print axioms commonZero_singleton_transitive
#print axioms commonZero_singleton_transitive_refl
#print axioms pos_vacuous
#print axioms zero_fails
#print axioms zero_empty_inst
#print axioms chain_agree
#print axioms chain3_one_step_ne_two
#print axioms chain3_not_pos_ne_two
#print axioms chain3_not_zero_ne_two
#print axioms chain3_pos_ne_zero
#print axioms chain3_not_zero_ne_zero

end Cslib.Epistemic.CommonKnowledgePositiveTests
