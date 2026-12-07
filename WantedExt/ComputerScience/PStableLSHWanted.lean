/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing
public import MathlibExt.Probability.StableDistribution
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

namespace Cslib.Algorithms.Lean.LocalitySensitiveHashing.PStable

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

/-- The floor bucket of a projection with width `w` and shift `b`. -/
def bucket (w b x : ℝ) : ℤ := ⌊(x + b) / w⌋

/-- Lebesgue measure normalized on the half-open shift interval. -/
def shiftLaw (w : ℝ) : Measure ℝ := cond volume (Set.Ico 0 w)

theorem shiftLaw_probability (w : ℝ) (hw : 0 < w) : IsProbabilityMeasure (shiftLaw w) := by
  apply cond_isProbabilityMeasure_of_finite
  · simp [Real.volume_Ico, hw]
  · simp [Real.volume_Ico]

/-- `true` selects the standard Gaussian law; `false` selects the standard Cauchy law. -/
def scalarLaw (gaussian : Bool) : Measure ℝ :=
  if gaussian then gaussianReal 0 1 else cauchyMeasure 0 1

instance scalarLaw_probability (gaussian : Bool) : IsProbabilityMeasure (scalarLaw gaussian) := by
  cases gaussian
  · exact instIsProbabilityMeasure_cauchyMeasure 0 1
  · exact (MathlibExt.Probability.StableDistribution.isStable_gaussianReal 0 1).1

/-- The probability of equality of the two actual hash outputs. -/
def collisionProbability {Ω X Y : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (h : Ω → X → Y) (u v : X) : ℝ :=
  (μ {ω | h ω u = h ω v}).toReal

/-- Collision probability at scalar separation `c`, with independent projection and shift. -/
def collisionCurve (gaussian : Bool) (w c : ℝ) : ℝ :=
  collisionProbability ((scalarLaw gaussian).prod (shiftLaw w))
    (fun s z => bucket w s.2 (s.1 * z)) c 0

/-- The projection law in an orthonormal coordinate system. -/
def projectionLaw {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (gaussian : Bool) (basis : OrthonormalBasis ι ℝ E) : Measure E :=
  if gaussian then stdGaussian E else
    (Measure.pi (fun _ : ι => cauchyMeasure 0 1)).map (fun a => ∑ i, a i • basis i)

instance projectionLaw_probability {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (gaussian : Bool) (basis : OrthonormalBasis ι ℝ E) :
    IsProbabilityMeasure (projectionLaw gaussian basis) := by
  cases gaussian <;> simp only [projectionLaw, Bool.false_eq_true, ↓reduceIte]
  · apply MeasureTheory.instIsProbabilityMeasureMap
  · infer_instance

/-- Euclidean distance for Gaussian projections, and coordinate `ℓ₁` distance for Cauchy ones. -/
def projectionDistance {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gaussian : Bool) (basis : OrthonormalBasis ι ℝ E) (u v : E) : ℝ :=
  if gaussian then ‖u - v‖ else ∑ i, |⟪basis i, u - v⟫|

/-- The projection-and-shift hash with integer output. -/
def projectionHash {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ℝ) (s : E × ℝ) (v : E) : ℤ := bucket w s.2 ⟪s.1, v⟫

/-- A Boolean probe preserving the collision of an arbitrary original input pair. -/
def pairHash {Ω X Y : Type*} [DecidableEq Y] (h : Ω → X → Y) (u v : X)
    (ω : Ω) (t : Bool) : Bool := if t then decide (h ω u = h ω v) else true

/-- The distance between the two probe inputs is the original pair's distance. -/
def pairDistance (c : ℝ) (s t : Bool) : ℝ := if s = t then 0 else c

/-- Testing all input pairs with Boolean probes is exactly the original measurable collision
bounds. This uses the finite-output sensitivity API without restricting the original input set. -/
theorem pairwiseSensitivity_iff {Ω X Y : Type*} [MeasurableSpace Ω] [DecidableEq Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → X → Y) (d : X → X → ℝ)
    (hd : ∀ x, d x x = 0) (r₁ r₂ p₁ p₂ : ℝ) (h₁ : 0 ≤ r₁) (h₁₂ : r₁ < r₂) :
    (∀ u v, IsLocalitySensitive (pairDistance (d u v)) μ (pairHash h u v) r₁ r₂ p₁ p₂) ↔
      ∀ u v, MeasurableSet {ω | h ω u = h ω v} ∧
        (d u v ≤ r₁ → p₁ ≤ collisionProbability μ h u v) ∧
        (r₂ ≤ d u v → collisionProbability μ h u v ≤ p₂) := by
  constructor
  · intro hs u v
    have hp := (isLocalitySensitive_iff _ μ (pairHash h u v) r₁ r₂ p₁ p₂).mp (hs u v)
    exact ⟨by simpa [pairHash] using hp.2.1 false true,
      by simpa [pairDistance, pairHash, collisionProbability] using hp.2.2.1 false true,
      by simpa [pairDistance, pairHash, collisionProbability] using hp.2.2.2 false true⟩
  · intro hs u v
    apply (isLocalitySensitive_iff _ μ (pairHash h u v) r₁ r₂ p₁ p₂).mpr
    refine ⟨h₁₂, ?_⟩
    have hdiag : p₁ ≤ 1 := by
      simpa [collisionProbability] using (hs u u).2.1 (by simpa [hd] using h₁)
    have hr₂ : ¬ r₂ ≤ 0 := not_le.mpr (lt_of_le_of_lt h₁ h₁₂)
    simpa [Bool.forall_bool, pairDistance, pairHash, collisionProbability, hdiag, hr₂]
      using hs u v

/-- **Collision probabilities for p-stable locality-sensitive hashing**, for `p = 2` and `p = 1`.
The hash is `floor((inner a v + b) / w)`, where `w > 0` and `b` is independently uniform on
`[0,w)`. Fixed projections give the triangular collision kernel; a scaled projection law gives
its integral. Standard Gaussian projections have Euclidean scale, and independent standard
Cauchy coordinates have coordinate `ℓ₁` scale. The Gaussian integral and both closed forms hold
at positive separation. Both collision curves are positive and strictly decreasing on `[0,∞)`.
The inclusive near and far bounds hold for every original input pair.

The existing `IsLocalitySensitive` API requires finite outputs. Its application to Boolean probes
of every pair is equivalent to those original bounds by `pairwiseSensitivity_iff`; the actual
integer-output hash and its probabilities are retained. An arbitrary orthonormal basis describes
the finite coordinate system for the Cauchy model, and the measurable structure is Borel.

Source: M. Datar, N. Immorlica, P. Indyk and V. S. Mirrokni, "Locality-Sensitive Hashing Scheme
Based on p-Stable Distributions", Proceedings of the 20th Symposium on Computational Geometry,
2004. -/
theorem_wanted collisionProbability_pStable (w : ℝ) (hw : 0 < w) :
    (∀ x y : ℝ, collisionProbability (shiftLaw w) (fun b z => bucket w b z) x y =
      max 0 (1 - |x - y| / w)) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (x y : Ω → ℝ) (hx : Measurable x) (hy : Measurable y)
      (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) (hc : 0 ≤ c)
      (hlaw : ν.map (fun a => x a - y a) = μ.map (fun z => c * z)),
      collisionProbability (ν.prod (shiftLaw w))
        (fun s t => bucket w s.2 (if t then x s.1 else y s.1)) true false =
          ∫ z, max 0 (1 - c * |z| / w) ∂μ) ∧
    MathlibExt.Probability.StableDistribution.IsStable (cauchyMeasure 0 1) 1 ∧
    (∀ c : ℝ, 0 < c →
      collisionCurve true w c =
        ∫ t in (0 : ℝ)..w, (2 / c) * gaussianPDFReal 0 1 (t / c) * (1 - t / w) ∧
      collisionCurve true w c = (gaussianReal 0 1 {z : ℝ | |z| ≤ w / c}).toReal -
        (2 * c / (Real.sqrt (2 * Real.pi) * w)) *
          (1 - Real.exp (-(w ^ 2) / (2 * c ^ 2))) ∧
      collisionCurve false w c = (2 / Real.pi) * Real.arctan (w / c) -
        (c / (Real.pi * w)) * Real.log (1 + w ^ 2 / c ^ 2)) ∧
    (∀ gaussian : Bool, collisionCurve gaussian w 0 = 1 ∧
      (∀ c : ℝ, 0 ≤ c → 0 < collisionCurve gaussian w c) ∧
      StrictAntiOn (collisionCurve gaussian w) (Set.Ici 0)) ∧
    (∀ (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (basis : OrthonormalBasis ι ℝ E) (gaussian : Bool),
      let ν := projectionLaw gaussian basis
      let d := projectionDistance gaussian basis
      let σ := ν.prod (shiftLaw w)
      letI := shiftLaw_probability w hw
      (∀ u v : E,
        ν.map (fun a => ⟪a, u - v⟫) = (scalarLaw gaussian).map (fun z => d u v * z) ∧
        ν.map (fun a => ⟪a, u - v⟫) =
          (if gaussian then gaussianReal 0 (Real.toNNReal (d u v ^ 2))
            else cauchyMeasure 0 (Real.toNNReal (d u v))) ∧
        collisionProbability σ (projectionHash w) u v = collisionCurve gaussian w (d u v)) ∧
      (∀ (r₁ r₂ : ℝ) (h₁ : 0 ≤ r₁) (h₁₂ : r₁ < r₂),
        collisionCurve gaussian w r₂ < collisionCurve gaussian w r₁ ∧
        (∀ u v : E, MeasurableSet {s | projectionHash w s u = projectionHash w s v} ∧
          (d u v ≤ r₁ → collisionCurve gaussian w r₁ ≤
            collisionProbability σ (projectionHash w) u v) ∧
          (r₂ ≤ d u v → collisionProbability σ (projectionHash w) u v ≤
            collisionCurve gaussian w r₂)) ∧
        ∀ u v : E, IsLocalitySensitive (pairDistance (d u v)) σ
          (pairHash (projectionHash w) u v) r₁ r₂
          (collisionCurve gaussian w r₁) (collisionCurve gaussian w r₂)))

end

end Cslib.Algorithms.Lean.LocalitySensitiveHashing.PStable
