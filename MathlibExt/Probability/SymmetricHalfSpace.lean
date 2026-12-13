/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Order.CompletePartialOrder

/-!
# Symmetric probability measures give affine half-spaces mass one half

Let `μ` be a probability measure on `ℝ^d × ℝ` invariant under `(v, t) ↦ (-v, -t)`. If the hyperplane
`⟪v, x⟫ + t = 0` is `μ`-null, then the half-space `⟪v, x⟫ + t ≤ 0` has measure `1 / 2`: the
symmetry swaps it with the opposite closed half-space, and the two cover the space up to the null
hyperplane.

## Main results

* `MeasureTheory.toReal_measure_inner_add_le_zero_eq_half`
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- If `μ` is a symmetric probability measure on `EuclideanSpace ℝ (Fin d) × ℝ` and
`μ {p | ⟪p.1, x⟫ + p.2 = 0} = 0`, then `(μ {p | ⟪p.1, x⟫ + p.2 ≤ 0}).toReal = 1 / 2`. -/
theorem toReal_measure_inner_add_le_zero_eq_half
    {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsProbabilityMeasure μ]
    (hμ_symm :
      Measure.map
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          (-(p.1), -(p.2))) μ = μ)
    (x : EuclideanSpace ℝ (Fin d))
    (hzero : μ {p | inner ℝ (p.1) x + p.2 = 0} = 0) :
    (μ {p | inner ℝ (p.1) x + p.2 ≤ 0}).toReal = 1 / 2 := by
  let f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p => inner ℝ (p.1) x + p.2
  let T : EuclideanSpace ℝ (Fin d) × ℝ →
      EuclideanSpace ℝ (Fin d) × ℝ :=
    fun p => (-(p.1), -(p.2))
  let A : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | f p ≤ 0}
  let B : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | 0 ≤ f p}
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  have hT : Measurable T := by
    dsimp [T]
    fun_prop
  have hA : MeasurableSet A := by
    dsimp [A]
    exact measurableSet_le hf measurable_const
  have hmap : Measure.map T μ = μ := by
    simpa [T] using hμ_symm
  have hAB : μ A = μ B := by
    calc
      μ A = (Measure.map T μ) A := by rw [hmap]
      _ = μ (T ⁻¹' A) := Measure.map_apply hT hA
      _ = μ B := by
        apply congrArg (fun s => μ s)
        ext p
        change (f (T p) ≤ 0) ↔ (0 ≤ f p)
        have hneg : f (T p) = -f p := by
          change
            inner ℝ (-(p.1)) x + (-(p.2)) =
              -(inner ℝ (p.1) x + p.2)
          rw [inner_neg_left]
          ring
        rw [hneg]
        constructor <;> intro h <;> linarith
  have hne : ∀ᵐ p ∂μ, f p ≠ 0 := by
    refine ae_iff.2 ?_
    simpa [f] using hzero
  have hBcomp : μ B = μ Aᶜ := by
    apply measure_congr
    filter_upwards [hne] with p hp
    change (0 ≤ f p) ↔ ¬(f p ≤ 0)
    constructor
    · intro h
      exact not_le_of_gt (lt_of_le_of_ne h (Ne.symm hp))
    · intro h
      exact (lt_of_not_ge h).le
  have hsymcomp : μ A = μ Aᶜ := hAB.trans hBcomp
  have hsum : μ A + μ Aᶜ = 1 := by
    have hdisj : Disjoint A Aᶜ := by
      apply Set.disjoint_left.2
      intro p hpA hpAc
      exact hpAc hpA
    calc
      μ A + μ Aᶜ = μ (A ∪ Aᶜ) := by
        exact (measure_union hdisj hA.compl).symm
      _ = 1 := by simp
  have hsum_real :
      (μ A).toReal + (μ Aᶜ).toReal = 1 := by
    have h := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_ne_top μ A)
      (measure_ne_top μ Aᶜ)] at h
    norm_num at h
    exact h
  have heq_real :
      (μ A).toReal = (μ Aᶜ).toReal :=
    congrArg ENNReal.toReal hsymcomp
  have hhalf : (μ A).toReal = (1 : ℝ) / 2 := by
    linarith
  simpa [A, f] using hhalf

end MeasureTheory
