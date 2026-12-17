/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.BoundedDepthFrege

/-! # The shallow-conclusion comparison of the two PK depth bounds -/

namespace Cslib.Logic.BoundedDepthFrege

open MathlibExt.Logic.LKSoundness (PForm)

/-- **Cut-depth and all-formula depth for a shallow conclusion.** When the conclusion has
alternation depth at most `k`, it has a PK proof with cut formulas of depth at most `k` exactly
when it has a PK proof with every formula of depth at most `k`.

Source: [Y. Filmus, T. Pitassi and R. Santhanam, *Exponential Lower Bounds for AC₀-Frege Imply
Superpolynomial Frege Lower Bounds* (§2, authors' PDF p. 6)][filmus2011frege]. -/
public theorem_wanted cutDepth_iff_boundedDepth {a : PForm} {k : Nat} (ha : depth a ≤ k) :
    (∃ p : PKProof a, p.IsCutDepth k) ↔ ∃ p : PKProof a, p.IsBoundedDepth k

end Cslib.Logic.BoundedDepthFrege
