/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Stutter invariance of LTL without next
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.LTL.Stutter

/-!
# Stutter invariance of LTL without next
-/

@[expose] public section

namespace Cslib.Logic.LTLStutterInvariantWanted

open Cslib.LTL Cslib.LTL.Word

/-- **LTL without next is invariant under stuttering.** Infinite words over sets of atomic
propositions that are stutter equivalent satisfy exactly the same next-free LTL formulas.
The valuation is membership in the current letter. `StutterEquiv` uses matching positive
finite blocks and allows adjacent blocks with equal labels, so it also includes an infinite
final constant block, subdivided into finite blocks.

Sources: C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008,
Section 7.7; J.-P. Katoen, *Model Checking*, Lecture 17: Partial-order reduction,
RWTH Aachen University, 2019, "Stutter equivalence";
A. Kučera and J. Strejček, "The stuttering principle revisited: on the expressiveness of
nested X and U operators in the logic LTL", CSL 2002, LNCS 2471, Section 2;
L. Lamport, "What good is temporal logic?", *Information Processing 83*, 1983. -/
public theorem_wanted ltl_stutter_invariant_wanted :
    ∀ (Atom : Type*) (σ σ' : Cslib.ωSequence (Set Atom)) (φ : Formula Atom),
      StutterEquiv (fun s a => a ∈ s) σ σ' → NextFree φ →
        (Satisfies (fun s a => a ∈ s) σ φ ↔ Satisfies (fun s a => a ∈ s) σ' φ)

end Cslib.Logic.LTLStutterInvariantWanted
