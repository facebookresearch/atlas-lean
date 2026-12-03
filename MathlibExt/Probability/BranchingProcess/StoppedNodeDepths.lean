/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Stopped node depths of an oriented coalescent point process

At height `T`, read a sequence of independent depths in plane order, retaining depths up to
and including `T` and stopping *before* the first depth strictly above `T`. A retained string
of length `k` describes a tree with `k + 1` tips. Coordinates are not sorted by magnitude.

Reference: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 4–5, equation (1).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace MathlibExt.Probability.ReducedSplitting

/-- Cylinder specifying the `k` retained depths by plane position, followed by a strict
exceedance. The coordinate at index `k` is a stop mark, not a depth of the tree. -/
def stoppedCylinder (T : ℝ) (k : ℕ) (B : ℕ → Set ℝ) : Set (ℕ → ℝ) :=
  (Finset.range (k + 1) : Set ℕ).pi fun i => if i = k then Ioi T else B i ∩ Iic T

/-- Rectangle probabilities for the entire stopped list, including its terminal tail factor. -/
theorem measure_stoppedCylinder (ν : Measure ℝ) [IsProbabilityMeasure ν] (T : ℝ) (k : ℕ)
    (B : ℕ → Set ℝ) (hB : ∀ i, MeasurableSet (B i)) :
    Measure.infinitePi (fun _ : ℕ => ν) (stoppedCylinder T k B) =
      (∏ i ∈ Finset.range k, ν (B i ∩ Iic T)) * ν (Ioi T) := by
  unfold stoppedCylinder
  rw [Measure.infinitePi_pi, Finset.prod_range_succ]
  · simp only [↓reduceIte]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [(Finset.mem_range.mp hi).ne]
  · intro i _
    split
    · exact measurableSet_Ioi
    · exact (hB i).inter measurableSet_Iic

/-- With `k + 1` tips the unrestricted stopped rectangle has shifted-geometric mass.
The continuation parameter uses `≤ T`, so this formula even allows a depth atom at `T`.
For an atomless depth law this is also `P(H < T)`. -/
theorem tipCount_mass (ν : Measure ℝ) [IsProbabilityMeasure ν] (T : ℝ) (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).real (stoppedCylinder T k (fun _ => univ)) =
      (1 - ν.real (Iic T)) * ν.real (Iic T) ^ k := by
  have h := probReal_compl_eq_one_sub (μ := ν) (measurableSet_Iic (a := T))
  rw [compl_Iic] at h
  rw [← h]
  simp [measureReal_def, measure_stoppedCylinder, ENNReal.toReal_mul, mul_comm, ENNReal.toReal_pow]

/-- For a depth law without an atom at the cutoff, the continuation parameter is the
strict probability `P(H < T)` used in Lambert's shifted-geometric formula. -/
theorem tipCount_mass_of_no_atom (ν : Measure ℝ) [IsProbabilityMeasure ν] (T : ℝ)
    (h : ν {T} = 0) (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).real (stoppedCylinder T k (fun _ => univ)) =
      (1 - ν.real (Iio T)) * ν.real (Iio T) ^ k := by
  have he := congrArg ENNReal.toReal (measure_congr (Iio_ae_eq_Iic' h))
  change ν.real (Iio T) = ν.real (Iic T) at he
  rw [tipCount_mass, he]

/-- With positive stopping probability the finite strata exhaust mass one, including when
all mass stops immediately. -/
theorem hasSum_tipCount (ν : Measure ℝ) [IsProbabilityMeasure ν] (T : ℝ)
    (hp : 0 < ν.real (Ioi T)) :
    HasSum (fun k => (Measure.infinitePi (fun _ : ℕ => ν)).real
      (stoppedCylinder T k (fun _ => univ))) 1 := by
  have h := probReal_compl_eq_one_sub (μ := ν) (measurableSet_Iic (a := T))
  rw [compl_Iic] at h
  have ha : ν.real (Iic T) < 1 := by linarith
  simp only [tipCount_mass]
  simpa [(sub_pos.mpr ha).ne'] using
    (hasSum_geometric_of_lt_one (measureReal_nonneg (μ := ν) (s := Iic T)) ha).mul_left
      (1 - ν.real (Iic T))

/-- Reciprocal of the strict tail; its probability interpretation requires positive tail. -/
noncomputable def inverseTail (ν : Measure ℝ) (t : ℝ) : ℝ := (ν.real (Ioi t))⁻¹

/-- Density on the `k + 1` tip stratum in *plane* coordinates, relative to Lebesgue measure
on `(0,T)^k`. The singleton tree has density `1/F(T)` on the empty product. -/
noncomputable def planeLikelihood (q : ℝ) (f : ℝ → ℝ) {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  q * ∏ i, f (x i)

/-- Integrating the plane-coordinate likelihood on any measurable rectangle is the stopped
cylinder probability. The coordinate-density hypothesis is one-dimensional; neither
independence nor joint normalization is postulated here. -/
theorem integral_planeLikelihood (ν : Measure ℝ) [IsProbabilityMeasure ν] (T : ℝ) (f : ℝ → ℝ)
    (hf : ∀ A, MeasurableSet A → (∫ x in A ∩ Ioo 0 T, f x) = ν.real (A ∩ Iic T))
    (k : ℕ) (B : ℕ → Set ℝ) (hB : ∀ i, MeasurableSet (B i)) :
    (∫ x, planeLikelihood (1 / inverseTail ν T) f x
      ∂Measure.pi (fun i : Fin k => volume.restrict (B i ∩ Ioo 0 T))) =
      (Measure.infinitePi (fun _ : ℕ => ν)).real (stoppedCylinder T k B) := by
  simp only [planeLikelihood, integral_const_mul, integral_fin_nat_prod_eq_prod,
    one_div, inverseTail, inv_inv, hf _ (hB _)]
  rw [Fin.prod_univ_eq_prod_range (fun i => ν.real (B i ∩ Iic T)) k]
  simp only [measureReal_def, measure_stoppedCylinder ν T k B hB, ENNReal.toReal_mul,
    ENNReal.toReal_prod]
  exact mul_comm ..

/-- Algebraic normalization by the count mass. When this mass is positive, each coordinate
is truncated and renormalized, and no terminal factor remains in the conditional density.
The algebraic identity uses totalized division even at `a = 0`. -/
theorem planeLikelihood_div_tipCount {q : ℝ} (a : ℝ) (hq : q ≠ 0) (f : ℝ → ℝ)
    {k : ℕ} (x : Fin k → ℝ) :
    planeLikelihood q f x / (q * a ^ k) = ∏ i, (f (x i) / a) := by
  rw [planeLikelihood, Finset.prod_div_distrib]
  simp [hq, mul_div_mul_left]

end MathlibExt.Probability.ReducedSplitting
