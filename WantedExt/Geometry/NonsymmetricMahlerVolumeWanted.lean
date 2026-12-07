/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Source record `OWR-16637-003`
# Nonsymmetric Mahler volume conjecture
Klartag1710.08084v1 pp1–2; Fradelizi–Meyer–Zvavitch2301.06131v1 pp3–4,15.
-/
module

public import MathlibExt.Analysis.InnerProductSpace.PolarSet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

open MeasureTheory
open MetaMathlibExt
open scoped ENNReal

namespace MathlibExt.Geometry.NonsymmetricMahlerVolumeWanted

/-- Volume product with the polar volume minimized over all centers in the body. -/
noncomputable def mahlerVolume {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  volume K * ⨅ x : K, volume (polarSet ((fun z => z - x.val) '' K))

/-- The nonsymmetric sharp lower bound, with equality for every full-dimensional simplex. -/
def conjecture : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
    (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
      (((n + 1 : ℕ) : ℝ≥0∞) ^ (n + 1) / (Nat.factorial n : ℝ≥0∞) ^ 2) ≤
        mahlerVolume (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∀ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
        (K : Set (EuclideanSpace ℝ (Fin n))) = convexHull ℝ (Set.range s.points) →
          mahlerVolume (K : Set (EuclideanSpace ℝ (Fin n))) =
            (((n + 1 : ℕ) : ℝ≥0∞) ^ (n + 1) / (Nat.factorial n : ℝ≥0∞) ^ 2)

-- Carried source audit `OWR-16637-003` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Lean statement implies both conjuncts of the target (lower bound and simplex
equality) directly; standard axioms; replayed. This records external mathematics; no external
Lean proof was replayed or imported by this migration. Source: OpenAI, The Mahler Conjecture for
General Convex Bodies (preprint, Sep 22 2026; family 087),
https://raw.githubusercontent.com/openai/math/main/preprints/The-Mahler-Conjecture-for-General-Convex-Bodies-September-22-2026/paper.pdf;
Published Lean statement and solution interface for NonsymmetricMahlerVolume,
https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/GeneralMahler.lean;
J. Reilly, Comparator and nanoda replay of the openai/math Lean corpus (Zenodo, Oct 2026),
https://zenodo.org/records/23505836; Post-Cutoff family tracker (read 31 Oct 2026),
https://postcutoff.com/science/openai-math/. Moved from
`OpenConjectures/Geometry/NonsymmetricMahlerVolume`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Geometry.NonsymmetricMahlerVolumeWanted
