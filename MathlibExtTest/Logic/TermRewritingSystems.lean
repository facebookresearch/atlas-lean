/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.TermRewritingSystems

/-!
# Tests for term rewriting systems
-/

@[expose] public section

namespace MathlibExtTest.Logic.TermRewritingSystems

open FirstOrder.Language.TermRewritingWanted

universe u v w

variable {L : FirstOrder.Language.{u, v}} {V : Type w}

/-- The empty set of rules is a term rewriting system. -/
example : (termRewritingSemantics L V).isSystem ∅ :=
  ((termRewritingSemantics L V).isSystem_iff ∅).2 fun _ _ h => absurd h (Set.notMem_empty _)

/-- A rule whose left side is a variable is not a legal rule. -/
example (x : V) :
    ¬ (termRewritingSemantics L V).isSystem {(FirstOrder.Language.Term.var x,
      FirstOrder.Language.Term.var x)} := fun h =>
  (((termRewritingSemantics L V).isSystem_iff _).1 h _ _ (Set.mem_singleton _)).1 x rfl

/-- Every substitution instance of a rule of a legal system is a rewrite step. -/
example (R : Set (L.Term V × L.Term V)) (hR : (termRewritingSemantics L V).isSystem R)
    (l r : L.Term V) (h : (l, r) ∈ R) (σ : V → L.Term V) :
    (termRewritingSemantics L V).step R (l.subst σ) (r.subst σ) :=
  (termRewritingSemantics L V).rule_step R hR l r h σ

/-- The empty system has no rewrite steps: the step relation is the least one. -/
example (s t : L.Term V) : ¬ (termRewritingSemantics L V).step ∅ s t := fun h =>
  (termRewritingSemantics L V).least ∅
    (((termRewritingSemantics L V).isSystem_iff ∅).2 fun _ _ h => absurd h (Set.notMem_empty _))
    (fun _ _ => False) (fun _ _ h => absurd h (Set.notMem_empty _)) (fun _ _ _ _ _ h => h) s t h

end MathlibExtTest.Logic.TermRewritingSystems
