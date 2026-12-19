/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.QueryAnsweringSpecialRelations

/-!
# Tests for query answering with special relations

Concrete two-relation signatures exercise transitive, transitive-closure and strict-linear-order
semantics, together with an open-world query-answering instance.
-/

namespace CSLibExtTest.Databases.QueryAnswering

open Cslib.Databases.QueryAnswering
open FirstOrder

private inductive Rel
  | base
  | distinguished
  deriving DecidableEq

private def signature : Signature Rel where
  arity := fun _ => 2
  base := {Rel.base}
  distinguished := {Rel.distinguished}
  covers := by
    ext r
    cases r <;> simp
  disjoint := by
    rw [Set.disjoint_left]
    intro r hrBase hrDist
    cases r <;> simp at hrBase hrDist
  distinguished_binary := by
    intro _ _
    rfl

private def closureSignature : TransitiveClosureSignature Rel where
  toSignature := signature
  baseOf
    | .base => .base
    | .distinguished => .base
  baseOf_mem := by
    intro r hr
    cases r <;> simp [signature] at hr ⊢
  baseOf_binary := by
    intro _ _
    rfl

private def argument {M : Type*} (a : signature.Atom M) (i : Fin 2) : M :=
  a.2 (Fin.cast (by simp [signature]) i)

/-- The distinguished relation is `<`; the base relation is empty. -/
private def orderedInstance : signature.Instance (Fin 3) :=
  {a | match a.1 with
    | .base => False
    | .distinguished => argument a 0 < argument a 1}

private theorem ordered_binaryRel_iff (x y : Fin 3) :
    orderedInstance.binaryRel Rel.distinguished rfl x y ↔ x < y := by
  change x < y ↔ x < y
  rfl

example : orderedInstance.HasTransitiveDistinguished := by
  intro r hr
  cases r with
  | base => simp [signature] at hr
  | distinguished =>
      refine ⟨?_⟩
      intro x y z hxy hyz
      exact ordered_binaryRel_iff x z |>.2
        (lt_trans (ordered_binaryRel_iff x y |>.1 hxy) (ordered_binaryRel_iff y z |>.1 hyz))

example : orderedInstance.HasStrictLinearOrderDistinguished := by
  intro r hr
  cases r with
  | base => simp [signature] at hr
  | distinguished =>
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · intro x hxx
        exact lt_irrefl x (ordered_binaryRel_iff x x |>.1 hxx)
      · refine ⟨?_⟩
        intro x y z hxy hyz
        exact ordered_binaryRel_iff x z |>.2
          (lt_trans (ordered_binaryRel_iff x y |>.1 hxy) (ordered_binaryRel_iff y z |>.1 hyz))
      · intro x y _ _ hxy
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact Or.inl (ordered_binaryRel_iff x y |>.2 hlt)
        · exact Or.inr (ordered_binaryRel_iff y x |>.2 hgt)

/-- The distinguished relation is defined to be the transitive closure of the base relation. -/
private def closureInstance : closureSignature.toSignature.Instance (Fin 3) :=
  {a | match a.1 with
    | .base => argument a 0 < argument a 1
    | .distinguished =>
        Relation.TransGen (fun x y : Fin 3 => x < y) (argument a 0) (argument a 1)}

private theorem closure_base_iff (x y : Fin 3) :
    closureInstance.binaryRel Rel.base rfl x y ↔ x < y := by
  change x < y ↔ x < y
  rfl

private theorem closure_distinguished_iff (x y : Fin 3) :
    closureInstance.binaryRel Rel.distinguished rfl x y ↔
      Relation.TransGen (fun x y : Fin 3 => x < y) x y := by
  change Relation.TransGen (fun x y : Fin 3 => x < y) x y ↔
    Relation.TransGen (fun x y : Fin 3 => x < y) x y
  rfl

example : closureSignature.HasTransitiveClosureDistinguished closureInstance := by
  intro r hr x y
  cases r with
  | base => simp [closureSignature, signature] at hr
  | distinguished =>
      rw [closure_distinguished_iff]
      have hrel :
          closureInstance.binaryRel (closureSignature.baseOf Rel.distinguished)
              (closureSignature.baseOf_binary Rel.distinguished hr) =
            fun a b : Fin 3 => a < b := by
        funext a b
        apply propext
        exact closure_base_iff a b
      rw [hrel]

private def noFacts : signature.FiniteFacts Empty where
  facts := ∅
  finite_facts := Set.finite_empty
  carrier_active := fun x => Empty.elim x

/-- A tautological Boolean query is entailed under transitive semantics. -/
example : QAtr signature noFacts ∅ (⊤ : signature.language.Sentence) := by
  intro M e I hactive hExt hT hSemantics
  simp [Signature.Instance.Realizes]

end CSLibExtTest.Databases.QueryAnswering
