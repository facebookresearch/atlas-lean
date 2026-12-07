/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.DA.EncodedDFA

@[expose] public section

namespace Cslib.Automata.RegularIntersectionEmptinessWanted

/-- **The regular intersection emptiness problem.** For a fixed language `P` of encoded
positive instances, `Int_Reg(P)` is the set of encoded DFAs whose accepted language meets `P`:
a DFA is a positive instance exactly when it accepts some word in `P`. This is also called
regular realizability `RR(P)` with filter language `P`. Classical equality is used only to
interpret the encoded DFA; no decidability assumption is made on `P`.

Source: Petra Wolf, "From decidability to undecidability by considering regular sets of
instances", *Theoretical Computer Science* 899 (2022), 25–38, Definition 1 and Section 1
of arXiv:1906.08027v2, https://doi.org/10.1016/j.tcs.2021.11.006. -/
public def_wanted regularIntersectionEmptiness {α : Type*} (P : Language α) :
    { problem : Set (EncodedDFA α) //
      ∀ A : EncodedDFA α, A ∈ problem ↔
        ∃ w : List α, w ∈ @EncodedDFA.language α (Classical.decEq α) A ∧ w ∈ P }

end Cslib.Automata.RegularIntersectionEmptinessWanted
