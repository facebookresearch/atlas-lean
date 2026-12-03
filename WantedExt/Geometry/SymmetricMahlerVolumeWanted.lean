/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The symmetric Mahler volume conjecture
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Analysis.Convex.HannerPolytope
public import MathlibExt.Analysis.Convex.OriginSymmetric
public import MathlibExt.Analysis.InnerProductSpace.PolarSet
public import Batteries.Util.ProofWanted

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Geometry.SymmetricMahlerVolumeWanted

/-- Euclidean `n`-space. -/
abbrev AmbientSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! The polar body of `K` with respect to the origin is the shared
`MetaMathlibExt.polarSet K = {y | ∀ x ∈ K, ⟪x, y⟫_ℝ ≤ 1}`, and central symmetry about the
origin is the shared `MetaMathlibExt.IsOriginSymmetric K`. -/

/-- The symmetric Mahler conjecture: an origin-symmetric convex body in
`ℝⁿ` has volume product at least `4ⁿ / n!`.

The displayed inequality has been multiplied by `n!` to avoid division in
`ENNReal`. -/
def conjecture : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ K : Set (AmbientSpace n),
      Convex ℝ K → IsCompact K → (0 : AmbientSpace n) ∈ interior K →
      MetaMathlibExt.IsOriginSymmetric K →
        (4 : ℝ≥0∞) ^ n ≤
          (Nat.factorial n : ℝ≥0∞) * volume K * volume (MetaMathlibExt.polarSet K)

/-- The conjectured equality cases in the symmetric Mahler inequality are
exactly the Hanner polytopes. The volume product is factorial-normalized as in
`conjecture`; this declaration neither assumes nor proves the inequality. -/
def hannerEqualityConjecture : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ K : Set (AmbientSpace n),
      Convex ℝ K → IsCompact K → (0 : AmbientSpace n) ∈ interior K →
      MetaMathlibExt.IsOriginSymmetric K →
        ((Nat.factorial n : ℝ≥0∞) * volume K * volume (MetaMathlibExt.polarSet K) =
            (4 : ℝ≥0∞) ^ n ↔
          MetaMathlibExt.IsHannerPolytope K)

/--
Claimed to hold (unrefereed): A comparator-accepted Lean proof (standard axioms, independently replayed) of a
statement that implies both registered targets after routine Fin n -> R / EuclideanSpace and
Hanner-class bridging. This records only the registered targets as reported, unrefereed. Retained
companion definitions are not promoted to proved or wanted assertions; no external proof was
replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target conjecture:
Targets: every n>0, compact convex origin-symmetric K with 0 in interior: 4^n <= n!|K||K°|, and
equality iff IsHannerPolytope K (Hanner class closed under invertible linear maps). Lean: same
hypotheses (nonempty interior + symmetry), coordinate polar on Fin n -> R (same as Euclidean
polar/volume), inequality and equality iff linear image of Hanner (intervals, products, joins
via Fin.append); the two Hanner classes coincide. A comparator-accepted Lean proof (standard
axioms, independently replayed) of a statement that implies both registered targets after
routine Fin n -> R / EuclideanSpace and Hanner-class bridging. Source: OpenAI, The symmetric
Mahler conjecture and its equality cases (preprint, Sep 22 2026; openai/math family 087),
https://raw.githubusercontent.com/openai/math/main/preprints/The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026/paper.pdf;
Published Lean statement and solution interface for SymmetricMahlerVolume,
https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/MahlerConjecture.lean;
J. Reilly, Comparator and nanoda replay of the openai/math Lean corpus (Zenodo, Oct 2026),
https://zenodo.org/records/23505836; Post-Cutoff family tracker (read 31 Oct 2026),
https://postcutoff.com/science/openai-math/; R. Assouline, Notes on OpenAI's proof of the
symmetric Mahler conjecture (work in progress, Nov 2026),
https://rotemassouline.github.io/symmetric-mahler/. Moved from
`OpenConjectures/Geometry/SymmetricMahlerVolume`.
-/
public theorem_wanted conjecture_holds : conjecture

/--
Claimed to hold (unrefereed): A comparator-accepted Lean proof (standard axioms, independently replayed) of a
statement that implies both registered targets after routine Fin n -> R / EuclideanSpace and
Hanner-class bridging. This records only the registered targets as reported, unrefereed. Retained
companion definitions are not promoted to proved or wanted assertions; no external proof was
replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
hannerEqualityConjecture: Targets: every n>0, compact convex origin-symmetric K with 0 in
interior: 4^n <= n!|K||K°|, and equality iff IsHannerPolytope K (Hanner class closed under
invertible linear maps). Lean: same hypotheses (nonempty interior + symmetry), coordinate polar
on Fin n -> R (same as Euclidean polar/volume), inequality and equality iff linear image of
Hanner (intervals, products, joins via Fin.append); the two Hanner classes coincide. A
comparator-accepted Lean proof (standard axioms, independently replayed) of a statement that
implies both registered targets after routine Fin n -> R / EuclideanSpace and Hanner-class
bridging. Source: OpenAI, The symmetric Mahler conjecture and its equality cases (preprint, Sep
22 2026; openai/math family 087),
https://raw.githubusercontent.com/openai/math/main/preprints/The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026/paper.pdf;
Published Lean statement and solution interface for SymmetricMahlerVolume,
https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/MahlerConjecture.lean;
J. Reilly, Comparator and nanoda replay of the openai/math Lean corpus (Zenodo, Oct 2026),
https://zenodo.org/records/23505836; Post-Cutoff family tracker (read 31 Oct 2026),
https://postcutoff.com/science/openai-math/; R. Assouline, Notes on OpenAI's proof of the
symmetric Mahler conjecture (work in progress, Nov 2026),
https://rotemassouline.github.io/symmetric-mahler/. Moved from
`OpenConjectures/Geometry/SymmetricMahlerVolume`.
-/
public theorem_wanted hannerEqualityConjecture_holds : hannerEqualityConjecture

end MathlibExt.Geometry.SymmetricMahlerVolumeWanted
