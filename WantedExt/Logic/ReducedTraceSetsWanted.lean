/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.Quaternion.ReducedTraceSets

public section

namespace Rat

/-- **Hasse principle for reduced-trace sets.** For nonzero rational `a` and `b` with
`0 < a ∨ 0 < b`, a rational `s` belongs to `S_{a,b}` if and only if its image belongs to
`S_{a,b}(ℚ_[p])` for every prime `p`. Positivity makes the real local condition automatic.

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), no. 3, 675–682, Lemma 2.2 and its proof, p. 3 of the
author's version with the corrections of April 15, 2019
(<https://math.mit.edu/~poonen/papers/ae.pdf>). -/
public theorem_wanted mem_reducedTraceSet_iff_forall_padic {a b : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpos : 0 < a ∨ 0 < b) (s : ℚ) :
    s ∈ QuaternionAlgebra.reducedTraceSet ℚ a b ↔
      ∀ (p : ℕ) [Fact p.Prime],
        (s : ℚ_[p]) ∈ QuaternionAlgebra.reducedTraceSet ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p])

end Rat
