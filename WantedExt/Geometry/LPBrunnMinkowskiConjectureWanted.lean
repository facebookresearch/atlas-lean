/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/LogBrunnMinkowski.lean` in openai/math,
revision `3344da59991ed94f9ba711217b29c1d760badfa6`: the abbreviation `Space` (here `Ambient`);
the definitions `IsConvexBody`, `OriginSymmetric`, `support` and `wulff` (here `IsConvexBody`,
`IsOriginSymmetric`, `supportValue` and `wulffBody`); `logCombination` (here the `p = 0` case of
`lpWulffData`, together with `lpCombination`); and the statement of the theorem `main`,
generalised here as `statement`.
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
-/

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Batteries.Util.ProofWanted

open Set
open MeasureTheory

namespace MathlibExt.Geometry.LPBrunnMinkowskiConjectureWanted

/-- The standard Euclidean realization of `ℝ^n`. -/
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A convex body is a compact convex set with nonempty interior. -/
def IsConvexBody {n : ℕ} (K : Set (Ambient n)) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- Symmetry through the origin. -/
def IsOriginSymmetric {n : ℕ} (K : Set (Ambient n)) : Prop :=
  ∀ x : Ambient n, x ∈ K ↔ -x ∈ K

/-- The support value `h_K(u) = sup {⟪x,u⟫ | x ∈ K}`. -/
noncomputable def supportValue {n : ℕ} (K : Set (Ambient n)) (u : Ambient n) : ℝ :=
  sSup ((fun x : Ambient n ↦ inner ℝ x u) '' K)

/-- The Wulff (Aleksandrov) body cut out by data on unit directions. -/
def wulffBody {n : ℕ} (f : Ambient n → ℝ) : Set (Ambient n) :=
  {x | ∀ u : Ambient n, ‖u‖ = 1 → inner ℝ x u ≤ f u}

/-- The Wulff data for the weighted `L_p` combination, including its logarithmic `p = 0` limit. -/
noncomputable def lpWulffData {n : ℕ} (p t : ℝ)
    (K C : Set (Ambient n)) (u : Ambient n) : ℝ :=
  if p = 0 then
    Real.rpow (supportValue K u) (1 - t) * Real.rpow (supportValue C u) t
  else
    Real.rpow
      ((1 - t) * Real.rpow (supportValue K u) p + t * Real.rpow (supportValue C u) p)
      (1 / p)

/-- For `0 ≤ p < 1`, the `L_p` combination is the Wulff/Aleksandrov body, not a formal support-function sum. -/
noncomputable def lpCombination {n : ℕ} (p t : ℝ)
    (K C : Set (Ambient n)) : Set (Ambient n) :=
  wulffBody (lpWulffData p t K C)

/-- The origin-symmetric `L_p` Brunn--Minkowski conjecture for every dimension, `0 ≤ p < 1`, and `0 ≤ t ≤ 1`. -/
def statement : Prop :=
  ∀ (n : ℕ) (p : ℝ), p ∈ Ico (0 : ℝ) 1 →
      ∀ K C : Set (Ambient n),
        IsConvexBody K → IsOriginSymmetric K →
        IsConvexBody C → IsOriginSymmetric C →
        ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
          volume (lpCombination p t K C) ≥
            ENNReal.rpow (volume K) (1 - t) * ENNReal.rpow (volume C) t

/--
`statement` in full, as a statement: for every `n`, every `p` with `0 ≤ p < 1`, all origin-symmetric
convex bodies `K` and `C` in `Ambient n` (compact convex sets with nonempty interior) and every
`t ∈ [0, 1]`, `volume (lpCombination p t K C) ≥ volume K ^ (1 - t) * volume C ^ t`. Here
`lpCombination p t K C` is the Wulff body `{x | ⟪x, u⟫ ≤ f u for every unit vector u}` of
`f u = ((1 - t) * h_K(u) ^ p + t * h_C(u) ^ p) ^ (1 / p)`, and of
`f u = h_K(u) ^ (1 - t) * h_C(u) ^ t` when `p = 0`, where `h_K(u) = sSup {⟪x, u⟫ | x ∈ K}`.

Milman (2025, §1; arXiv:2104.12408v5) writes, of the "Even log-Brunn–Minkowski Conjecture" of
Böröczky, Lutwak, Yang and Zhang: "The even log-Brunn–Minkowski conjecture (a.k.a. log-Minkowski
conjecture) is known to hold in the plane [18] …, but remains open in general for n ≥ 3." There [18]
is Böröczky, Lutwak, Yang and Zhang (2012). OpenAI's preprint "The logarithmic Brunn–Minkowski
conjecture" (OpenAI Math Release, 23 September 2026; unrefereed) states in its abstract: "We prove
the logarithmic Brunn–Minkowski conjecture for arbitrary origin-symmetric convex bodies in every
dimension."

Source: E. Milman, Centro-affine differential geometry and the log-Minkowski problem, J. Eur. Math.
Soc. 27(2) (2025), 709–772, §1, https://doi.org/10.4171/JEMS/1386; K. J. Böröczky, E. Lutwak, D.
Yang and G. Zhang, The log-Brunn–Minkowski inequality, Adv. Math. 231(3-4) (2012), 1974–1997,
https://doi.org/10.1016/j.aim.2012.07.015; OpenAI, The logarithmic Brunn–Minkowski conjecture
(manuscript, 23 September 2026), openai/math commit 231fff3d84,
https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/The-logarithmic-Brunn-Minkowski-conjecture-September-23-2026/paper.pdf,
abstract.
-/
theorem_wanted statement_holds : statement

end MathlibExt.Geometry.LPBrunnMinkowskiConjectureWanted
