/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.PlaceTransitionNet
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Algebra.Notation.Pi.Defs

/-!
# Monotonicity of Petri-net firing sequences
-/

set_option autoImplicit false

namespace Cslib.PlaceTransitionNet

/-- In an ordinary finite place/transition Petri net, adding a marking placewise preserves
both finite firing sequences, with the same added marking at the endpoint, and enablement
of a prescribed infinite transition sequence. Markings take values in `ℕ` without a capacity
bound. The finite place and transition types and nonempty vertex set are part of the net model.

Source: J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich, version of
18 June 2019, Definitions 1.3.2 and 1.3.4, Proposition 1.3.6 and Lemma 1.3.7
("Monotonicity lemma"), pp. 15–16,
https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf. -/
public theorem_wanted firing_sequences_add {P T : Type*} [Fintype P] [Fintype T]
    (N : PlaceTransitionNet P T) (hN : N.IsOrdinary) (M L : Marking P) :
    (∀ (σ : List T) (M' : Marking P),
      N.toLTS.MTr M σ M' → N.toLTS.MTr (M + L) σ (M' + L)) ∧
    (∀ σ : ωSequence T,
      (∃ Ms : ωSequence (Marking P), Ms 0 = M ∧ N.toLTS.OmegaExecution Ms σ) →
      ∃ Ms : ωSequence (Marking P), Ms 0 = M + L ∧ N.toLTS.OmegaExecution Ms σ)

end Cslib.PlaceTransitionNet
