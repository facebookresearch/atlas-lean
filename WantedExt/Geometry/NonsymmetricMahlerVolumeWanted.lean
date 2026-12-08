/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Nonsymmetric Mahler volume conjecture
Sources: Klartag, arXiv:1710.08084v1, pp. 1–2; Fradelizi, Meyer and Zvavitch, arXiv:2301.06131v1,
pp. 3–4 and 15.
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

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-16637-003`), CC BY 4.0. -/

/-- Volume product with the polar volume minimized over all centers in the body. -/
noncomputable def mahlerVolume {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  volume K * ⨅ x : K, volume (polarSet ((fun z => z - x.val) '' K))

/-- The nonsymmetric Mahler conjecture: for every `n > 0` and every convex body `K` in `ℝⁿ` with
nonempty interior, `(n + 1) ^ (n + 1) / (n!) ^ 2 ≤ mahlerVolume K`, with equality whenever `K` is
the convex hull of the vertices of an `n`-simplex. -/
def conjecture : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
    (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
      (((n + 1 : ℕ) : ℝ≥0∞) ^ (n + 1) / (Nat.factorial n : ℝ≥0∞) ^ 2) ≤
        mahlerVolume (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∀ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
        (K : Set (EuclideanSpace ℝ (Fin n))) = convexHull ℝ (Set.range s.points) →
          mahlerVolume (K : Set (EuclideanSpace ℝ (Fin n))) =
            (((n + 1 : ℕ) : ℝ≥0∞) ^ (n + 1) / (Nat.factorial n : ℝ≥0∞) ^ 2)

/--
The statement that for every `n > 0` and every convex body `K` in `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`)
with nonempty interior, `(n + 1) ^ (n + 1) / (n!) ^ 2 ≤ mahlerVolume K`, and
`mahlerVolume K = (n + 1) ^ (n + 1) / (n!) ^ 2` whenever `K` is the convex hull of the vertices of
an `n`-simplex. Here `mahlerVolume K = volume K * ⨅ x ∈ K, volume (polarSet (K - x))`, with
`polarSet L = {y | ∀ z ∈ L, ⟪z, y⟫_ℝ ≤ 1}`, `volume` Lebesgue measure, and values in `ℝ≥0∞`.

Fradelizi, Meyer and Zvavitch (2023) describe (abstract) "the Mahler conjecture on the lower bound
of P(K), which is still open", and state the lower bound, with equality if and only if `K` is a
simplex, as their Conjecture 1 (arXiv v1).

They also write (arXiv v1, §1) that "Mahler gave exact lower bounds for P(K) for n = 2 both in the
general case and in the centrally symmetric case", citing Mahler (1938) and Mahler (1939).

OpenAI, The Mahler Conjecture for General Convex Bodies, OpenAI Math Release preprint
(22 September 2026, github.com/openai/math), claims a proof; it is unrefereed.

Source: M. Fradelizi, M. Meyer and A. Zvavitch, Volume product, in Harmonic Analysis and Convexity,
De Gruyter (2023), 163–222, doi:10.1515/9783110775389-005 (abstract; Conjecture 1 and §1 read in
arXiv:2301.06131v1); K. Mahler, Ein Minimalproblem für konvexe Polygone, Mathematica (Zutphen) B 7
(1938), 118–127, and Ein Übertragungsprinzip für konvexe Körper, Časopis Pěst. Mat. Fys. 68 (1939),
no. 3, 93–102, doi:10.21136/CPMF.1939.109441, as cited by Fradelizi, Meyer and Zvavitch.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Geometry.NonsymmetricMahlerVolumeWanted
