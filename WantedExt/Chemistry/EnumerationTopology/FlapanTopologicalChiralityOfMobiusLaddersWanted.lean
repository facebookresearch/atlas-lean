/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.EnumerationTopology.SpatialGraphModels
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-! # Flapan topological chirality of Möbius ladders -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology

/-- The Möbius ladder `Mₙ` on `Fin (2 n)`: the loop `vᵢ ~ vᵢ₊₁` (indices mod `2 n`) and the
`n` rungs `vᵢ ~ vᵢ₊ₙ`. For `n = 3` it is `K₃,₃`. -/
def mobiusLadder (n : ℕ) : SimpleGraph (Fin (2 * n)) :=
  SimpleGraph.fromRel fun i j =>
    j.val = (i.val + 1) % (2 * n) ∨ j.val = (i.val + n) % (2 * n)

/-- The image of the loop `κ = v₁ v₂ ⋯ v₂ₙ v₁` of an embedded Möbius ladder. -/
def loopImage {n : ℕ} (f : SpatialGraph (mobiusLadder n)) : Set R3 :=
  ⋃ i : Fin (2 * n), ⋃ j : Fin (2 * n), ⋃ (_ : j.val = (i.val + 1) % (2 * n)),
    f.arc i j '' Set.Icc 0 1

/-- Topologically achiral with loop preserved: some orientation-reversing homeomorphism maps
`f(Mₙ)` and `f(κ)` onto themselves. -/
def IsAchiralLoopPreserved {n : ℕ} (f : SpatialGraph (mobiusLadder n)) : Prop :=
  ∃ h : R3 ≃ₜ R3, IsOrientationReversing h ∧ h '' f.image = f.image ∧
    h '' loopImage f = loopImage f

/-- Flapan: `M₃ ≅ K₃,₃`; for odd `n ≥ 3` every tame embedding of `Mₙ` is topologically chiral
with loop preserved; for even `n ≥ 4` some tame embedding is achiral with loop preserved.

Sources: E. Flapan, *Symmetries of Möbius ladders*, Math. Ann. 283 (1989), 271–283,
https://doi.org/10.1007/bf01446435; E. Flapan, *When Topology Meets Chemistry*, Cambridge
University Press, 2000, https://doi.org/10.1017/cbo9780511626272. -/
public theorem_wanted flapan_mobius_ladder_chirality :
    Nonempty (SimpleGraph.Iso (mobiusLadder 3) (completeBipartiteGraph (Fin 3) (Fin 3))) ∧
    (∀ n : ℕ, 3 ≤ n → Odd n → ∀ f : SpatialGraph (mobiusLadder n),
      ¬ IsAchiralLoopPreserved f) ∧
    ∀ n : ℕ, 4 ≤ n → Even n → ∃ f : SpatialGraph (mobiusLadder n), IsAchiralLoopPreserved f

end WantedExt.Chemistry.EnumerationTopology
