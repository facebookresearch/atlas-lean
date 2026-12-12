/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Module.Basic

namespace MathlibExt.Analysis.StrongerNormWanted

/-- **Domination by a stronger norm.** Let `N` and `P` be two norms on the same
vector space over a normed field. The norm `P` is *stronger than* `N` if there
is a real constant `c > 0` such that `N v ≤ c * P v` for every `v`.
The proposition is the subtype's value.
Stated over a general normed field, since the page does not name the field.

Source: Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With
Applications to Schrödinger Operators*, 2nd ed., AMS Graduate Studies in
Mathematics 157, §0.3, p. 24, definition (0.51),
<https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=36>. -/
public def_wanted isStrongerThan {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (P N : Norm E) (_hP : @NormedSpace.Core 𝕜 E _ _ _ P)
    (_hN : @NormedSpace.Core 𝕜 E _ _ _ N) :
    { Q : Prop // Q ↔ ∃ c : ℝ, 0 < c ∧ ∀ v : E, N.norm v ≤ c * P.norm v }

end MathlibExt.Analysis.StrongerNormWanted
