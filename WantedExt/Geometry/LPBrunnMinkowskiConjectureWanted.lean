/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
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
Claimed to hold (unrefereed): Target: all n, 0<=p<1, origin-symmetric convex bodies, 0<=t<=1: |Wulff body of
L_p data| >= |K|^(1-t)|C|^t (p=0 is the log combination). Lean proves the p=0 case for n>=1 with
the identical Wulff/log-combination definition; for 0<p<1 the power mean of support values
dominates the geometric mean, so the L_p body contains the log body (monotone implication
recorded by Boroczky-Lutwak-Yang-Zhang); n=0 is trivial. Target is source-faithful; Lean proves
the p=0 case with identical definitions, and for 0<p<1 the weighted power mean of positive
support values dominates the geometric mean, so the L_p Wulff body contains the log body (n=0
trivial). The existing target is claimed to hold. This records only the registered targets as externally
resolved. Retained companion definitions are not promoted to proved or wanted assertions; no
external proof was replayed or imported by this migration. Source: OpenAI, The logarithmic
Brunn-Minkowski conjecture (preprint, Sep 23 2026; family 091),
https://raw.githubusercontent.com/openai/math/main/preprints/The-logarithmic-Brunn-Minkowski-conjecture-September-23-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling, independent third party), independent replay
of lean/ComparatorChallenges/LogBrunnMinkowski.json / LogBrunnMinkowski.lean,
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
Joseph M. Reilly (Northeastern University), independent replay of LogBrunnMinkowski (in
formalization.yaml); J. Reilly, Comparator and nanoda replay of the openai/math Lean corpus
(Zenodo, Oct 2026), https://zenodo.org/records/23505836; Post-Cutoff family tracker (read 31 Oct
2026), https://postcutoff.com/science/openai-math/. Moved from
`OpenConjectures/Geometry/LPBrunnMinkowskiConjecture`.
-/
theorem_wanted statement_holds : statement

end MathlibExt.Geometry.LPBrunnMinkowskiConjectureWanted
