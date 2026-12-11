/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ComparatorChallenges/B_SphericalCodes.lean` (OpenAI, `openai/ten-proofs` at
`94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: OpenAI.
Adapted portions: the code constraint, cardinality supremum, and logarithmic limsup.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Order.LiminfLimsup
public import MathlibExt.Analysis.Asymptotics.LogCardinalityRate

import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Spherical code maximum and asymptotic rate

A spherical code in $\mathbb R^n$ is a finite subset of the unit sphere whose distinct points
have inner product at most $s$. Its largest possible size is defined as a supremum in the
extended naturals. For $s<1$, separation and compactness make the supremum finite and attained.
For $n>0$ a single unit vector gives a positive size at every cutoff. At $s=1/2$, the
inner-product condition is equivalent to pairwise center distance at least one, as in the
kissing configuration with sphere radius $1/2$. The rate is the real limsup of the base-two
logarithm of the natural-number size divided by dimension.

## References

* OpenAI, `ten-proofs`, `ComparatorChallenges/B_SphericalCodes.lean`, `SphericalCode`,
  `sphericalCodeNumber` and `kissingNumber` (lines 151–163).
  <https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L151-L163>
* OpenAI, same file, `sphericalCodeRate` (lines 239–244).
  <https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L239-L244>
-/

@[expose] public section

open scoped ENNReal InnerProductSpace NNReal Topology

namespace MathlibExt.Geometry.SphericalCode

open MathlibExt.Asymptotics

variable {n : ℕ} {s : ℝ}

/-- **Admissible spherical codes.** A finite set $C$ in $\mathbb R^n$ is a spherical code at
cutoff $s$ if every point has norm one and distinct points of $C$ have inner product at most $s$.
The empty set is allowed, and neither the dimension nor the cutoff is restricted.

Source: OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science* (updated August 6,
2026), a preprint, Chapter 2, Section 1 (p. 28), where a spherical code in the unit
sphere has maximum inner product at most $s$ when distinct points have inner product at most $s$.
https://cdn.openai.com/pdf/ten-proofs-oai.pdf

Source: Claimed statement: `SpherePacking.SphericalCode`, in OpenAI's formal development
`openai/ten-proofs` at `94bc0feb`, `ComparatorChallenges/B_SphericalCodes.lean`, lines 151–157,
expressed as a predicate on finite sets rather than a bundled type.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L151-L157 -/
def IsSphericalCode (s : ℝ) (C : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  (C : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.sphere 0 1 ∧
    (C : Set (EuclideanSpace ℝ (Fin n))).Pairwise (fun x y ↦ ⟪x, y⟫_ℝ ≤ s)

/-- **Norm and inner-product test for spherical codes.** A finite set is admissible at cutoff
$s$ exactly when its points have norm one and the inner product of each distinct pair is at
most $s$. -/
lemma isSphericalCode_iff {C : Finset (EuclideanSpace ℝ (Fin n))} :
    IsSphericalCode s C ↔
      (∀ x ∈ C, ‖x‖ = 1) ∧
        (C : Set (EuclideanSpace ℝ (Fin n))).Pairwise (fun x y ↦ ⟪x, y⟫_ℝ ≤ s) := by
  simp only [IsSphericalCode, Set.subset_def, Finset.mem_coe, Metric.mem_sphere, dist_zero_right]

private lemma inner_le_iff_sqrt_le_dist {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hs : s ≤ 1) :
    ⟪x, y⟫_ℝ ≤ s ↔ Real.sqrt (2 * (1 - s)) ≤ dist x y := by
  rw [← sq_le_sq₀ (Real.sqrt_nonneg _) dist_nonneg, Real.sq_sqrt (by linarith), dist_eq_norm,
    norm_sub_sq_real, hx, hy]
  constructor <;> intro h <;> linarith

/-- **Kissing configuration criterion.** At cutoff $1/2$ a finite set is admissible exactly
when its points have norm one and distinct points are at distance at least one. For balls of
radius $1/2$, these are the distances required of the centers of neighbors of a central ball at
zero: they touch the central ball and their interiors are pairwise disjoint. -/
lemma isSphericalCode_half_iff {C : Finset (EuclideanSpace ℝ (Fin n))} :
    IsSphericalCode (1 / 2) C ↔
      (∀ x ∈ C, ‖x‖ = 1) ∧
        (C : Set (EuclideanSpace ℝ (Fin n))).Pairwise (fun x y ↦ 1 ≤ dist x y) := by
  have hs : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hδ : Real.sqrt (2 * (1 - (1 / 2 : ℝ))) = 1 := by norm_num
  rw [isSphericalCode_iff]
  refine and_congr_right fun hnorm ↦ ⟨?_, ?_⟩
  · intro h x hx y hy hxy
    rw [← hδ]
    exact (inner_le_iff_sqrt_le_dist (hnorm x hx) (hnorm y hy) hs).mp (h hx hy hxy)
  · intro h x hx y hy hxy
    apply (inner_le_iff_sqrt_le_dist (hnorm x hx) (hnorm y hy) hs).mpr
    rw [hδ]
    exact h hx hy hxy

/-- **Spherical code cardinality supremum.** For dimension $n$ and cutoff $s$, take the supremum
$M(n,s)$ of the cardinalities of admissible finite sets in $\mathbb N\cup\{\infty\}$. This is
zero if all admissible sets are empty, and infinity if their sizes are unbounded. By
`isSphericalCode_half_iff`, the supremum at $s=1/2$ also counts the largest kissing
configuration in dimension $n$.

Source: OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science* (updated August 6,
2026), a preprint, Chapter 2, Section 1 (p. 28), where $A(n,s)$ is the largest size of a
spherical code in the unit sphere of $\mathbb R^n$ with maximum inner product at most $s$.
https://cdn.openai.com/pdf/ten-proofs-oai.pdf

Source: Claimed statement: `SpherePacking.sphericalCodeNumber` and `SpherePacking.kissingNumber`,
in OpenAI's formal development `openai/ten-proofs` at `94bc0feb`,
`ComparatorChallenges/B_SphericalCodes.lean`, lines 159–163.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L159-L163 -/
noncomputable def sphericalCodeMaximum (n : ℕ) (s : ℝ) : ℕ∞ :=
  ⨆ C : {C : Finset (EuclideanSpace ℝ (Fin n)) // IsSphericalCode s C}, (C.val.card : ℕ∞)

/-- **Upper bounds on spherical code sizes.** The cardinality supremum is at most $m$ exactly
when each admissible finite set has cardinality at most $m$ in the extended naturals. -/
lemma sphericalCodeMaximum_le_iff {m : ℕ∞} :
    sphericalCodeMaximum n s ≤ m ↔
      ∀ C : Finset (EuclideanSpace ℝ (Fin n)), IsSphericalCode s C → (C.card : ℕ∞) ≤ m := by
  rw [sphericalCodeMaximum, iSup_le_iff]
  exact Subtype.forall

/-- **Finiteness of the spherical code maximum.** In every dimension $n$, the cardinality
supremum is finite for any real cutoff $s<1$. -/
lemma sphericalCodeMaximum_lt_top (hs : s < 1) : sphericalCodeMaximum n s < ⊤ := by
  let δ := Real.sqrt (2 * (1 - s))
  have hδ : 0 < δ := Real.sqrt_pos.2 (by linarith)
  let ε : ℝ≥0 := ⟨δ / 4, by positivity⟩
  have hε : ε ≠ 0 := by
    refine ne_of_gt ?_
    change 0 < δ / 4
    positivity
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  obtain ⟨N, _, hN, hcover⟩ := Metric.exists_finite_isCover_of_isCompact hε
    (isCompact_sphere _ _ : IsCompact S)
  refine (sphericalCodeMaximum_le_iff.2 ?_).trans_lt
    ((Metric.packingNumber_two_mul_le_externalCoveringNumber ε S).trans_lt
      (hcover.externalCoveringNumber_le_encard.trans_lt hN.encard_lt_top))
  intro C hC
  rw [← Set.encard_coe_eq_coe_finsetCard]
  refine Metric.IsSeparated.encard_le_packingNumber hC.1 ?_
  intro x hx y hy hxy
  obtain ⟨hnorm, hinner⟩ := isSphericalCode_iff.mp hC
  have hsep : δ ≤ dist x y :=
    (inner_le_iff_sqrt_le_dist (hnorm x hx) (hnorm y hy) hs.le).mp (hinner hx hy hxy)
  -- Packing uses strict separation, whereas the code allows equality at distance δ.
  rw [edist_nndist, ENNReal.coe_lt_coe]
  change (2 : ℝ) * (δ / 4) < dist x y
  linarith

/-- **Attainment of the spherical code maximum.** For $s<1$, an admissible finite set has
cardinality equal to the cardinality supremum in dimension $n$. -/
lemma exists_card_eq_sphericalCodeMaximum (n : ℕ) (hs : s < 1) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin n)),
      IsSphericalCode s C ∧ (C.card : ℕ∞) = sphericalCodeMaximum n s := by
  have : Nonempty {C : Finset (EuclideanSpace ℝ (Fin n)) // IsSphericalCode s C} :=
    ⟨⟨∅, isSphericalCode_iff.2 (by simp)⟩⟩
  obtain ⟨C, hC⟩ := ENat.exists_eq_iSup_of_lt_top (sphericalCodeMaximum_lt_top (n := n) hs)
  exact ⟨C.val, C.property, hC⟩

/-- **Positivity in positive dimension.** If $n>0$, the spherical code cardinality supremum
is positive at every real cutoff $s$. -/
lemma sphericalCodeMaximum_pos (hn : 0 < n) : 0 < sphericalCodeMaximum n s := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have hx : ‖x‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one i
  have hC : IsSphericalCode s {x} := by
    refine isSphericalCode_iff.2 ⟨?_, ?_⟩
    · intro y hy
      rwa [Finset.mem_singleton.mp hy]
    · simp
  have h := (sphericalCodeMaximum_le_iff (m := sphericalCodeMaximum n s)).mp le_rfl {x} hC
  have h₁ : (1 : ℕ∞) ≤ sphericalCodeMaximum n s := by
    simpa only [Finset.card_singleton, Nat.cast_one] using h
  exact zero_lt_one.trans_le h₁

/-- **Asymptotic spherical code rate.** At real cutoff $s$, the rate is the real limsup over
natural $n\to\infty$ of $n^{-1}\log_2(M(n,s).\mathrm{toNat})$. The natural-number conversion
sends infinity to zero, `Real.logb` sends zero to zero, and the term at $n=0$ is zero by
Lean's convention for division by zero. This definition makes no assertion of convergence or
boundedness of the sequence at an arbitrary cutoff.

Source: OpenAI, `ten-proofs`, `ComparatorChallenges/B_SphericalCodes.lean`, lines 239–244.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L239-L244 -/
noncomputable def sphericalCodeRate (s : ℝ) : ℝ :=
  logCardinalityRate (fun n ↦ (sphericalCodeMaximum n s).toNat)

/-- **Rate of a convergent normalized size sequence.** If the base-two logarithm of the
natural-number cardinality supremum divided by dimension converges to $r$, the spherical code
rate is $r$. -/
lemma sphericalCodeRate_eq_of_tendsto {r : ℝ}
    (h : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (sphericalCodeMaximum n s).toNat / (n : ℝ))
      Filter.atTop (𝓝 r)) : sphericalCodeRate s = r :=
  h.limsup_eq

end MathlibExt.Geometry.SphericalCode
