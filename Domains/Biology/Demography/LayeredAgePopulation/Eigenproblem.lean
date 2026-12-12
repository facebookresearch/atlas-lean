/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.LayeredAgePopulation.Characteristic
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Right and adjoint age profiles for the leading mode -/

open Finset Matrix MeasureTheory Polynomial Set

@[expose] public section

namespace Domains.Biology.Demography.LayeredAgePopulation

variable {n : ℕ} (M : Parameters n)

/-- Integral pairing of two age profiles, summed over all layers.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.3](https://arxiv.org/abs/1712.05372v1). -/
noncomputable def agePair (N φ : Fin (n + 1) → ℝ → ℝ) : ℝ :=
  ∑ j, ∫ a in Ioi 0, N j a * φ j a

/-- The bounded continuous nonnegative adjoint profile. Offspring at division are read at
age zero in the child layer, so the adjoint equation uses the transpose of the daughter matrix.
The derivative at age zero is taken from the age half-line.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, (D) and (13)](https://arxiv.org/abs/1712.05372v1). -/
structure IsAdjoint (r : ℝ) (φ : Fin (n + 1) → ℝ → ℝ) : Prop where
  /-- Continuity on the age half-line. -/
  continuous : ∀ j, ContinuousOn (φ j) (Ici 0)
  /-- A common upper bound on all the absolute values. -/
  bounded : ∃ B : ℝ, ∀ j a, 0 ≤ a → |φ j a| ≤ B
  /-- Nonnegativity on the age half-line. -/
  nonneg : ∀ j a, 0 ≤ a → 0 ≤ φ j a
  /-- The strong adjoint equation with a right derivative at zero. -/
  ode : ∀ j a, 0 ≤ a → HasDerivWithinAt (φ j)
    ((r + M.rate j a) * φ j a - M.rate j a * ∑ i, daughterMatrix M i j * φ i 0) (Ici 0) a

/-- The normalized primal and dual eigenfunctions at the same growth rate. `v` is the
age-zero trace of the primal profile; its age dependence is the discounted survival (10).

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, (P), (D), and (10)–(11)](https://arxiv.org/abs/1712.05372v1).

The primal transport sign follows (3) and (10) rather than the inconsistent sign in the
operator display in (P). -/
structure IsEigenTriple (r : ℝ) (v : Fin (n + 1) → ℝ) (φ : Fin (n + 1) → ℝ → ℝ) : Prop where
  /-- The right profile has nonnegative age-zero values. -/
  nonneg : ∀ j, 0 ≤ v j
  /-- The right density is integrable in each layer. -/
  integrable : ∀ j, IntegrableOn (modeProfile M r v j) (Ioi 0)
  /-- Birth boundary at age zero. -/
  boundary : characteristicMatrix M r *ᵥ v = 0
  /-- The total mass of the right profile is one. -/
  mass : agePair (modeProfile M r v) (fun _ _ => 1) = 1
  /-- The left function solves the adjoint equation. -/
  adjoint : IsAdjoint M r φ
  /-- The left and right profiles are paired to one. -/
  normalization : agePair (modeProfile M r v) φ = 1

/-- A positive bounded adjoint weight for one isolated layer's Euler–Lotka root. Its value
at zero sets the scale of the weighted `L¹` norm.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, (4) and Lemma 19](https://arxiv.org/abs/1712.05372v1). -/
structure IsIsolatedWeight (j : Fin (n + 1)) (growth : ℝ) (ψ : ℝ → ℝ) : Prop where
  /-- Strictly positive initial value. -/
  initial_pos : 0 < ψ 0
  /-- The solution selected for large-time comparison is bounded. -/
  bounded : ∃ B : ℝ, ∀ a ≥ 0, |ψ a| ≤ B
  /-- The weight is positive on the age half-line. -/
  pos : ∀ a ≥ 0, 0 < ψ a
  /-- The differential equation with its own layer-specific intrinsic rate. -/
  ode : ∀ a ≥ 0, HasDerivWithinAt ψ
    ((growth + M.rate j a) * ψ a - 2 * stay M j * M.rate j a * ψ 0) (Ici 0) a

/-- In the common leading frame, the layer error measured against its isolated adjoint weight.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Theorem 12](https://arxiv.org/abs/1712.05372v1). -/
noncomputable def layerError (r : ℝ) (v : Fin (n + 1) → ℝ) (η : ℝ)
    (ρ : Fin (n + 1) → ℝ → ℝ → ℝ) (ψ : Fin (n + 1) → ℝ → ℝ)
    (j : Fin (n + 1)) (t : ℝ) : ℝ :=
  ∫ a in Ioi 0, |Real.exp (-r * t) * ρ j t a - η * modeProfile M r v j a| * ψ j a

/-- The leading rate is at least every intrinsic rate and is uniquely attained at its layer.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Hypothesis/Definition 7](https://arxiv.org/abs/1712.05372v1). -/
theorem leading_isGreatest {growth : Fin (n + 1) → ℝ} {c : Fin (n + 1)}
    (h : IsLeading growth c) : IsGreatest (Set.range growth) (growth c) := by
  refine ⟨⟨c, rfl⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  by_cases hj : j = c
  · exact le_of_eq (congrArg growth hj)
  · exact (h j hj).le

/-- For the leading, normalized eigenpair under the hypotheses of `first_cell_mean_limit`,
this is the multiplicative coefficient of the renormalized mean from a single newborn in the
first layer. It consists of the leading-layer normalization and the upstream product of
discounted transitions. The product is one if the first layer leads. For arbitrary rates and
trace vectors this is only a totalized real expression: for example, `v c = 0` makes the
outer division evaluate to zero, without a mean-limit interpretation.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, (15), (41), (46)–(49)](https://arxiv.org/abs/1712.05372v1).

The upstream product comes from the proof, which includes it also for the leading-layer mean. -/
noncomputable def firstCellFactor (r : ℝ) (v : Fin (n + 1) → ℝ) (c : Fin (n + 1)) : ℝ :=
  (∏ i ∈ univ.filter (fun i => i < c),
    (2 * advance M i * transform M i r) / (1 - 2 * stay M i * transform M i r)) /
      (2 * stay M c * v c * ∫ a in Ioi 0, a * Real.exp (-r * a) * divisionDensity M c a)

end Domains.Biology.Demography.LayeredAgePopulation
