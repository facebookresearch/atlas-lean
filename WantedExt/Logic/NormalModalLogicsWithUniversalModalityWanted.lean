/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.Hilbert
public import CSLibExt.Logics.Modal.UniversalModality

@[expose] public section

namespace Cslib.Logic.NormalModalLogicsWithUniversalModalityWanted

open Cslib.Modal.Universal

/-- A normal modal logic with the universal modality lies between `Ku` and `K4u` exactly
when it contains `Ku` and is contained in `K4u`. Normality, including the propositional
tautologies, all six schemes, both necessitations, modus ponens and uniform substitution,
is `IsNormal`; the endpoints are the existing least normal logic and its least extension
by ordinary transitivity. The nominal-free two-box language uses `ℕ` for the countably
infinite variable supply and falsity and implication as a complete Boolean basis.

Source: F. Wolter and M. Zakharyaschev, "Undecidability of the unification and admissibility
problems for modal and description logics", ACM Transactions on Computational Logic 9(4),
2008, doi:10.1145/1380572.1380574; arXiv:cs/0609052v1,
https://arxiv.org/abs/cs/0609052v1, Section 2, definitions of the language, normal logics,
`Ku`, `K4u`, and logics between them. -/
public def_wanted betweenKuAndK4u :
    { between : {L : Set (Formula ℕ) // IsNormal L} → Prop //
      ∀ L, between L ↔ Ku ℕ ⊆ L.val ∧ L.val ⊆ K4u ℕ }

end Cslib.Logic.NormalModalLogicsWithUniversalModalityWanted
