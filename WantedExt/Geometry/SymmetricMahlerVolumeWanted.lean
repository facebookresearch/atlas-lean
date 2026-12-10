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
The statement that for every `n > 0` and every compact convex `K ⊆ ℝⁿ` (`EuclideanSpace ℝ (Fin n)`)
with `0` in its interior and `x ∈ K ↔ -x ∈ K` for every `x`,
`4 ^ n ≤ n! * volume K * volume (polarSet K)` in `ℝ≥0∞`, where
`polarSet K = {y | ∀ x ∈ K, ⟪x, y⟫_ℝ ≤ 1}` and `volume` is Lebesgue measure.

Fradelizi, Meyer and Zvavitch (2023; arXiv v1) state this inequality, with equality exactly for
Hanner polytopes, as their Conjecture 2, and write (§1) that "to find the exact lower bounds is
still an open conjecture".

They write (§1) that "Mahler gave exact lower bounds for P(K) for n = 2 both in the general case and
in the centrally symmetric case", citing Mahler (1938) and Mahler (1939), and present (§1;
attributed in §3.5) "a very recent solution for symmetric 3-dimensional bodies", due to Iriyeh and
Shibata (2020).

OpenAI, The symmetric Mahler conjecture and its equality cases, OpenAI Math Release preprint
(22 September 2026, github.com/openai/math), claims a proof in every dimension; it is unrefereed.

Source: M. Fradelizi, M. Meyer and A. Zvavitch, Volume product, in Harmonic Analysis and Convexity,
De Gruyter (2023), 163–222, doi:10.1515/9783110775389-005 (quoted from arXiv:2301.06131v1); K.
Mahler, Ein Minimalproblem für konvexe Polygone, Mathematica (Zutphen) B 7 (1938), 118–127, and Ein
Übertragungsprinzip für konvexe Körper, Časopis Pěst. Mat. Fys. 68 (1939), no. 3, 93–102,
doi:10.21136/CPMF.1939.109441, as cited by Fradelizi, Meyer and Zvavitch; H. Iriyeh and M. Shibata,
Symmetric Mahler's conjecture for the volume product in the 3-dimensional case, Duke Math. J. 169
(2020), no. 6, 1077–1134, doi:10.1215/00127094-2019-0072.
-/
public theorem_wanted conjecture_holds : conjecture

/--
The statement that for every `n > 0` and every compact convex `K ⊆ ℝⁿ` (`EuclideanSpace ℝ (Fin n)`)
with `0` in its interior and `x ∈ K ↔ -x ∈ K` for every `x`,
`n! * volume K * volume (polarSet K) = 4 ^ n` in `ℝ≥0∞` if and only if `IsHannerPolytope K`. Here
`polarSet K = {y | ∀ x ∈ K, ⟪x, y⟫_ℝ ≤ 1}`, `volume` is Lebesgue measure, and the Hanner polytopes
are the smallest family containing `[-1, 1] ⊆ ℝ¹` and closed under invertible linear images and
under `ℓ∞` sums (products) and `ℓ1` sums (convex hulls of `K × {0} ∪ {0} × L`) of two Hanner
polytopes of positive dimensions.

Fradelizi, Meyer and Zvavitch (2023; arXiv v1) include this characterisation in their Conjecture 2
("with equality if and only if K is a Hanner polytope") and write (§1) that "to find the exact lower
bounds is still an open conjecture".

They write (§3) that the case of equality in dimension 2 "was obtained [...] by Reisner [...] for
centrally symmetric bodies", citing Reisner (1985). Iriyeh and Shibata (2020, abstract) show that
for every 3-dimensional centrally symmetric convex body K "the volume product |K||K∘| is greater
than or equal to 32/3 with equality if and only if K or K∘ is a parallelepiped".

OpenAI, The symmetric Mahler conjecture and its equality cases, OpenAI Math Release preprint
(22 September 2026, github.com/openai/math), claims a proof in every dimension; it is unrefereed.

Source: M. Fradelizi, M. Meyer and A. Zvavitch, Volume product, in Harmonic Analysis and Convexity,
De Gruyter (2023), 163–222, doi:10.1515/9783110775389-005 (quoted from arXiv:2301.06131v1); S.
Reisner, Random polytopes and the volume-product of symmetric convex bodies, Math. Scand. 57 (1985),
386–392, doi:10.7146/math.scand.a-12124; H. Iriyeh and M. Shibata, Symmetric Mahler's conjecture for
the volume product in the 3-dimensional case, Duke Math. J. 169 (2020), no. 6, 1077–1134,
doi:10.1215/00127094-2019-0072, abstract.
-/
public theorem_wanted hannerEqualityConjecture_holds : hannerEqualityConjecture

end MathlibExt.Geometry.SymmetricMahlerVolumeWanted
