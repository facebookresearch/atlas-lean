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

/-- For coordinate sets `Bᵢ`, the cylinder consists of sequences `h` with
`hᵢ ∈ Bᵢ ∩ (−∞,T]` for `0 ≤ i < k` and `hₖ > T`. Later coordinates do not matter. The
first `k` coordinates are retained in plane order, not sorted; the last is only a stop mark.
Thus `k = 0` represents one tip, not extinction.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 4–5, coalescent point processes (stopping rule, inverse tail and
tip-count law). -/
def stoppedCylinder (T : ℝ) (k : ℕ) (B : ℕ → Set ℝ) : Set (ℕ → ℝ) :=
  (Finset.range (k + 1) : Set ℕ).pi fun i => if i = k then Ioi T else B i ∩ Iic T

/-- For i.i.d. real depths with probability law `ν` and measurable sets `Bᵢ`, the probability
of exactly `k` retained depths in those sets, in plane order, is
`(∏_{i<k} ν(Bᵢ ∩ (−∞,T])) · ν((T,∞))`. Equality with `T` is retained; stopping requires
a strict exceedance. For `k = 0` only the tail factor remains. For comparison,
`MathlibExt.Probability.GaltonWatson.cppTreeProb` assigns a point mass to an integer-depth
list with an explicit root entry; it is not this real-valued cylinder probability.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 4–5, coalescent point processes (stopping rule, inverse tail and
tip-count law). -/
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

/-- For i.i.d. depths with probability law `ν`, let `a = ν((−∞,T])`. The event of `k`
retained coordinates before the first depth strictly above `T` has probability `(1−a)a^k`: it
represents `k+1` tips. The formula allows an atom at the cutoff, which contributes to `a`.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 4–5, coalescent point processes (stopping rule, inverse tail and
tip-count law). -/
theorem tipCount_mass (ν : Measure ℝ) [IsProbabilityMeasure ν] (T : ℝ) (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).real (stoppedCylinder T k (fun _ => univ)) =
      (1 - ν.real (Iic T)) * ν.real (Iic T) ^ k := by
  have h := probReal_compl_eq_one_sub (μ := ν) (measurableSet_Iic (a := T))
  rw [compl_Iic] at h
  rw [← h]
  simp [measureReal_def, measure_stoppedCylinder, ENNReal.toReal_mul, mul_comm, ENNReal.toReal_pow]

/-- If the common probability law `ν` gives `{T}` mass zero, let `a = ν((−∞,T)) = P(H<T)`.
The probability of `k+1` tips is `(1−a)a^k` for each natural `k`. The atom hypothesis is
needed to use the strict continuation probability rather than `P(H≤T)`.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 4–5, coalescent point processes (stopping rule, inverse tail and
tip-count law). -/
theorem tipCount_mass_of_no_atom (ν : Measure ℝ) [IsProbabilityMeasure ν] (T : ℝ)
    (h : ν {T} = 0) (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).real (stoppedCylinder T k (fun _ => univ)) =
      (1 - ν.real (Iio T)) * ν.real (Iio T) ^ k := by
  have he := congrArg ENNReal.toReal (measure_congr (Iio_ae_eq_Iic' h))
  change ν.real (Iio T) = ν.real (Iic T) at he
  rw [tipCount_mass, he]

/-- For i.i.d. depths with probability law `ν`, put `q = ν((T,∞))`. If `q > 0`, the masses
of the finite tip-count strata sum to one: `∑_{k≥0} q(1−q)^k = 1`, where `k` counts the
retained depths and `k+1` the tips. This includes immediate stopping with probability one.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 4–5, coalescent point processes (stopping rule, inverse tail and
tip-count law). -/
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

/-- The reciprocal strict tail `F(t) = 1 / ν.real((t,∞))`. For a probability measure and
positive tail this is `1/P(H>t)`; Lean's total inverse returns zero at a zero denominator.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 4–5, coalescent point processes (stopping rule, inverse tail and
tip-count law). -/
noncomputable def inverseTail (ν : Measure ℝ) (t : ℝ) : ℝ := (ν.real (Ioi t))⁻¹

/-- The function `x ↦ q · ∏_{i<k} f(xᵢ)` on real tuples of length `k`, in plane order;
for `k = 0` its value is `q`. The definition assumes no positivity, support, or density.

For the stopped-law interpretation, let `ν` be the common probability law of i.i.d. depths,
`q = P(H>T)`, and suppose `∫_{A ∩ (0,T)} f(x) dx = ν.real(A ∩ (−∞,T])` for every measurable
`A`. Thus `f` represents the entire retained measure, not just its part inside `(0,T)`;
in particular, an atom at `T` is retained but cannot be represented by this density.
For measurable sets `Bᵢ`, the integral over `∏_{i<k} (Bᵢ ∩ (0,T))` is the joint probability
`q · ∏_{i<k} ν.real(Bᵢ ∩ (−∞,T])` of those `k` depths followed by a strict exceedance.
No positive count mass is needed for this joint rectangle identity.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, p. 5, equation (1) (oriented likelihood); rectangle and normalization
identities here. -/
noncomputable def planeLikelihood (q : ℝ) (f : ℝ → ℝ) {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  q * ∏ i, f (x i)

/-- Let `ν` be a probability measure and suppose the integral of `f` over `A ∩ (0,T)` equals
`ν.real(A ∩ (−∞,T])` for every measurable `A`. For `q = 1 / inverseTail ν T` and measurable
coordinate sets `Bᵢ`, integrating `q · ∏_{i<k} f(xᵢ)` against the product of Lebesgue
measures restricted to `Bᵢ ∩ (0,T)` gives the stopped cylinder's probability: the first
`k` depths lie in their indicated sets at or below `T` and the next depth exceeds `T`.
This is the joint stratum mass, not a probability conditioned on `k+1` tips.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, p. 5, equation (1) (oriented likelihood); rectangle and normalization
identities here. -/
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

/-- For real `q ≠ 0`, any real `a`, any `f : ℝ → ℝ` and any real tuple `x` of length `k`,
`(q · ∏_{i<k} f(xᵢ)) / (q · a^k) = ∏_{i<k} (f(xᵢ) / a)`. This algebraic identity uses
total division; it does not assume `a ≠ 0` or assert a probability law.

For i.i.d. depths of law `ν`, take `q = P(H>T)` and `a = P(H≤T)`. Suppose `f` is a density
of the entire retained measure: `∫_{A ∩ (0,T)} f(x) dx = ν.real(A ∩ (−∞,T])` for every
measurable `A`. If `q · a^k > 0`, conditioning on exactly `k` retained depths divides their
joint rectangle mass by `q · a^k`. The conditional density on `(0,T)^k` is then the product
on the right, including the empty product `1` for `k = 0`. There is no conditional-density
claim for a zero-mass count or for a retained atom missed by `f`.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, p. 5, equation (1) (oriented likelihood); rectangle and normalization
identities here. -/
theorem planeLikelihood_div_tipCount {q : ℝ} (a : ℝ) (hq : q ≠ 0) (f : ℝ → ℝ)
    {k : ℕ} (x : Fin k → ℝ) :
    planeLikelihood q f x / (q * a ^ k) = ∏ i, (f (x i) / a) := by
  rw [planeLikelihood, Finset.prod_div_distrib]
  simp [hq, mul_div_mul_left]

end MathlibExt.Probability.ReducedSplitting
