/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Small triangles in the unit disk
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Geometry.SmallTrianglesUnitDiskWanted

/-! Source record `GREEN-050`. -/

noncomputable section

/-- Points of the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- The `i`-th Cartesian coordinate of `p`. -/
def coord (p : Point) (i : Fin 2) : ℝ :=
  (WithLp.ofLp p) i

/-- The ordinary unsigned Euclidean area of the triangle with vertices `a`,
`b`, and `c`. -/
def triangleArea (a b c : Point) : ℝ :=
  |(coord b 0 - coord a 0) * (coord c 1 - coord a 1) -
    (coord b 1 - coord a 1) * (coord c 0 - coord a 0)| / 2

/-- `p` lies in the closed unit disk, `‖p‖ ≤ 1`. -/
def InUnitDisk (p : Point) : Prop :=
  ‖p‖ ≤ 1

/-- For every positive `ε`, every sufficiently large `n`-point subset of the
Euclidean unit disk determines a triangle of area at most `n ^ (-2 + ε)`. -/
def conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ threshold : ℕ, ∀ n : ℕ, threshold ≤ n →
    ∀ P : Finset Point, P.card = n → (∀ p ∈ P, InUnitDisk p) →
      ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          triangleArea a b c ≤ Real.rpow (n : ℝ) (-2 + ε)

end

/--
Claimed not to hold (unrefereed): Lean construction directly refutes the n^(-2+o(1)) small-triangle conjecture as
registered. This records external mathematics; no external Lean proof was replayed or imported
by this migration. Source: OpenAI, A power improvement in the Heilbronn triangle lower bound
(preprint, Sep 25 2026; family 191),
https://raw.githubusercontent.com/openai/math/main/preprints/A-power-improvement-in-the-Heilbronn-triangle-lower-bound-September-25-2026/main.pdf;
Published Lean statement and solution interface for SmallTrianglesUnitDisk,
https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/HeilbronnTriangle.lean;
J. Reilly, Comparator and nanoda replay of the openai/math Lean corpus (Zenodo, Oct 2026),
https://zenodo.org/records/23505836; Post-Cutoff family tracker (read 31 Oct 2026),
https://postcutoff.com/science/openai-math/. Moved from
`OpenConjectures/Geometry/SmallTrianglesUnitDisk`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Geometry.SmallTrianglesUnitDiskWanted
