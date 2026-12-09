/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Foundations.Relation.Defs

@[expose] public section

namespace MathlibExt.Logic.TerminatingNormalizingWanted

universe u

open Relation

/-- A terminating abstract reduction system is normalizing: every element has a normal form.
`Terminating r` is well-foundedness of the inverse relation; `Normalizing r` means every
element reaches an element with no successor. The carrier `A` is nonempty, as for an abstract
reduction system. The converse fails: on `Bool` with `a = false` and `b = true`, the relation
`fun x _ => x = false` (so `a → a` and `a → b`) is normalizing but not terminating.

Source: U. Waldmann, *Automated Reasoning*, winter semester 2019/20, Section 1.2, Lemma 1.1
and the note after it, p. 4, https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf; also
`Relation.Terminating.to_normalizing` in CSLib (`Cslib/Foundations/Relation/Termination.lean`). -/
public theorem_wanted terminating_implies_normalizing
    (A : Type u) [Nonempty A] (r : A → A → Prop) :
    (Terminating r → Normalizing r) ∧
      (Normalizing (fun x _ : Bool => x = false) ∧
        ¬ Terminating (fun x _ : Bool => x = false))

end MathlibExt.Logic.TerminatingNormalizingWanted
