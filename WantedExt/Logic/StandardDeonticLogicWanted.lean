/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.Hilbert

/-!
# Standard deontic logic
-/

@[expose] public section

namespace MathlibExt.Logic.StandardDeonticLogicWanted

open Cslib.Modal

universe u v

/-- Soundness of standard deontic logic (SDL, also called KD): every formula derivable in
K with all instances of axiom D is valid at every world of every serial Kripke model.
The modal box represents obligation, and axiom D expresses that a formula and its negation
cannot both be obligatory. Nonemptiness of the world type is included in `KripkeModel`.

Sources: P. McNamara and F. Van De Putte, "Deontic Logic", Stanford Encyclopedia of Philosophy,
Fall 2024, §§2.1–2.3 and note 20,
https://plato.stanford.edu/archives/fall2024/entries/logic-deontic/;
J. F. Horty, "Reasoning with moral conflicts", Noûs 37(4) (2003), Appendix A.2,
https://doi.org/10.1046/j.1468-0068.2003.00452.x. -/
public theorem_wanted soundness {Atom : Type u} {World : Type v}
    (model : KripkeModel World Atom)
    (serial : ∀ world, ∃ next, model.rel world next)
    {phi : Formula Atom} (h : Derivable (Set.range Formula.axiomD) phi) :
    model.Valid phi

end MathlibExt.Logic.StandardDeonticLogicWanted
