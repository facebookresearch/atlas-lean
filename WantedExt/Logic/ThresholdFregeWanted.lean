/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.ThresholdFrege

/-! # Soundness and completeness of threshold logic -/

namespace Cslib.Logic.ThresholdFrege

/-- **Soundness and completeness of TC$^0$-Frege.** An individual threshold formula has a
sequent proof exactly when it evaluates to true under every Boolean valuation.

Source: [S. Müller and I. Tzameret, *Short propositional refutations for dense random 3CNF
formulas* (Proposition 2.5, arXiv version p. 12)][muller2014short]. -/
public theorem_wanted proof_iff_tautology (a : Formula) :
    Nonempty (Proof a) ↔ ∀ v : Nat → Bool, a.eval v = true

end Cslib.Logic.ThresholdFrege
