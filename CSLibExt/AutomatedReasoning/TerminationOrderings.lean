/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Relation.Termination

@[expose] public section

namespace Cslib.AutomatedReasoning

open Relation

/-- **Termination via well-founded orderings.** Let `r` be the forward reduction relation of
an abstract reduction system on a nonempty carrier `A`. A strict partial ordering `s` is
well-founded in the descending direction when `Terminating s` holds, that is, when its
reverse relation is well-founded in Lean's orientation.

If `r` is contained in such an ordering, it terminates. Conversely, if `r` terminates, its
positive transitive closure `TransGen r` is an irreflexive, transitive, well-founded ordering.
Consequently `r` terminates if and only if it is contained in some well-founded strict
partial ordering on `A`. The carrier is nonempty by the abstract reduction system convention;
the conclusions also hold for an empty carrier. The containment implication needs only
well-foundedness of the containing relation, but the source states it for a strict order.

Source: U. Waldmann, *Automated Reasoning*, winter term 2019/20, §1.3, Lemmas 1.2–1.3 and
the proof of Lemma 1.3, p. 5, https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf.
The existence equivalence is derived here from Lemmas 1.2 and 1.3. -/
public theorem termination_via_well_founded_orderings
    (A : Type*) [_hA : Nonempty A] (r : A → A → Prop) :
    (∀ s : A → A → Prop, IsStrictOrder A s → Terminating s → Subrelation r s → Terminating r) ∧
    (Terminating r → IsStrictOrder A (TransGen r) ∧ Terminating (TransGen r)) ∧
    (Terminating r ↔ ∃ s : A → A → Prop, IsStrictOrder A s ∧ Terminating s ∧
      Subrelation r s) := by
  have hsub (s : A → A → Prop) (hs : Terminating s) (hrs : Subrelation r s) : Terminating r :=
    hs.of_le (subrelation_iff_le.mp hrs)
  have hclosure (hr : Terminating r) : IsStrictOrder A (TransGen r) ∧ Terminating (TransGen r) :=
    ⟨{ irrefl := hr.to_acyclic.irrefl, trans := fun _ _ _ => TransGen.trans }, hr.to_transGen⟩
  refine ⟨fun s _ hs hrs => hsub s hs hrs, hclosure, ?_⟩
  constructor
  · intro hr
    exact ⟨TransGen r, (hclosure hr).1, (hclosure hr).2, fun h => TransGen.single h⟩
  · rintro ⟨s, _, hs, hrs⟩
    exact hsub s hs hrs

end Cslib.AutomatedReasoning
