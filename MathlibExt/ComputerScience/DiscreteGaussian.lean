/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.MetricSpace.Bounded


/-!
# Discrete Gaussian on a lattice

The Gaussian function `gaussianFunction` and the Gaussian mass `gaussianMass` of a countable
set, and the existence of the discrete Gaussian (`discreteGaussian_exists`): for a full-rank
lattice in a finite-dimensional real inner-product space, width `s > 0` and any center, the
lattice mass is positive and finite, and the normalized Gaussian weights form a probability
mass function on the lattice.

Sources: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
Measures", SIAM Journal on Computing 37(1), 2007; O. Regev, "On Lattices, Learning with Errors,
Random Linear Codes, and Cryptography", Journal of the ACM 56(6), 2009.
-/

@[expose] public section

namespace Cslib.Crypto.DiscreteGaussian

set_option autoImplicit false

open scoped ENNReal

/-- Gaussian weight of `x` with width `s` and center `c`. -/
noncomputable def gaussianFunction {E : Type*} [NormedAddCommGroup E]
    (s : ℝ) (c x : E) : ℝ :=
  Real.exp (-Real.pi * ‖x - c‖ ^ 2 / s ^ 2)

/-- Gaussian mass of a countable set, allowing infinite mass. -/
noncomputable def gaussianMass {E : Type*} [NormedAddCommGroup E]
    (s : ℝ) (c : E) (A : Set E) : ℝ≥0∞ :=
  ∑' x : A, ENNReal.ofReal (gaussianFunction s c x)

/-- For width `s > 0`, Gaussian weights over a full-rank lattice are summable. The proof
compares them with the convergent lattice `p`-series `ZLattice.summable_norm_sub_rpow` at all
lattice points outside a ball around `c`, where the pointwise bound from
`rexp_neg_quadratic_isLittleO_rpow_atTop` holds. Only finitely many lattice points lie inside
that ball. -/
private lemma summable_gaussianFunction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (s : ℝ) (hs : 0 < s) (c : E) :
    Summable fun z : L ↦ gaussianFunction s c (z : E) := by
  have hrr : (-(Module.finrank ℤ L : ℝ) - 1) < -(Module.finrank ℤ L : ℝ) := by
    linarith
  have hsum : Summable fun z : L ↦ ‖(z : E) - c‖ ^ (-(Module.finrank ℤ L : ℝ) - 1) :=
    ZLattice.summable_norm_sub_rpow L _ hrr c
  have ha : -Real.pi / s ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (pow_pos hs 2)
  obtain ⟨R₀, hR⟩ := Filter.eventually_atTop.mp
    ((rexp_neg_quadratic_isLittleO_rpow_atTop (a := -Real.pi / s ^ 2) ha 0
      (-(Module.finrank ℤ L : ℝ) - 1)).bound one_pos)
  refine Summable.of_norm_bounded_eventually hsum ?_
  rw [Filter.eventually_cofinite]
  have H : IsClosed (L : Set E) := L.toAddSubgroup.isClosed_of_discreteTopology
  have hfin : (Metric.ball c R₀ ∩ (L : Set E)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_ball H
  refine (hfin.preimage_embedding (Function.Embedding.subtype _)).subset ?_
  intro z hz
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff,
    Metric.mem_ball] at hz ⊢
  refine ⟨?_, z.2⟩
  by_contra hcon
  push Not at hcon
  rw [dist_eq_norm] at hcon
  apply hz
  have hnorm : ‖gaussianFunction s c (z : E)‖ = gaussianFunction s c (z : E) :=
    Real.norm_eq_abs _ ▸ abs_of_pos (Real.exp_pos _)
  rw [hnorm]
  have hpt := hR _ hcon
  simp only [one_mul] at hpt
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hpt
  have hrw (t : ℝ) : -Real.pi / s ^ 2 * t ^ 2 + 0 * t
      = -Real.pi * t ^ 2 / s ^ 2 := by ring
  rw [hrw _] at hpt
  exact hpt

/-- **Discrete Gaussian on a lattice.** Let `L` be a full-rank lattice in a finite-dimensional
real inner-product space, let `s > 0`, and let `c` be any center. The Gaussian function is
`gaussianFunction s c x = exp (-π ‖x - c‖² / s²)`, and the Gaussian mass of a countable set is
its sum over that set. The lattice mass is positive and finite, and there is a probability
mass function on `L` assigning to each point its Gaussian weight divided by the lattice mass.

Set mass takes values in the extended nonnegative reals since a countable set can have infinite
mass. Discreteness and full rank are expressed by `DiscreteTopology L` and `IsZLattice ℝ L`;
finite-dimensionality supplies the ambient dimension. No convergence hypothesis is imposed on
`L`: finiteness of its mass is part of the wanted statement.

Sources: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
Measures", SIAM Journal on Computing 37(1), 2007; O. Regev, "On Lattices, Learning with Errors,
Random Linear Codes, and Cryptography", Journal of the ACM 56(6), 2009. -/
public theorem discreteGaussian_exists {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (s : ℝ) (hs : 0 < s) (c : E) :
    0 < gaussianMass s c (L : Set E) ∧ gaussianMass s c (L : Set E) ≠ ⊤ ∧
      ∃ D : PMF L, ∀ x : L,
        D x = ENNReal.ofReal (gaussianFunction s c (x : E)) / gaussianMass s c (L : Set E) := by
  have hsum := summable_gaussianFunction L s hs c
  have hM_eq : gaussianMass s c (L : Set E)
      = ∑' z : L, ENNReal.ofReal (gaussianFunction s c (z : E)) := rfl
  have hM0 : gaussianMass s c (L : Set E) ≠ 0 := by
    rw [hM_eq, ne_eq, tsum_eq_zero_iff]
    exact fun h => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' (h 0)
  have hMtop : gaussianMass s c (L : Set E) ≠ ⊤ := by
    rw [hM_eq, ← ENNReal.ofReal_tsum_of_nonneg
      (f := fun z : L => gaussianFunction s c (z : E))
      (fun z => (Real.exp_pos _).le) hsum]
    exact ENNReal.ofReal_ne_top
  have hMpos : 0 < gaussianMass s c (L : Set E) := pos_iff_ne_zero.mpr hM0
  refine ⟨hMpos, hMtop, ?_⟩
  refine ⟨⟨fun x : L => ENNReal.ofReal (gaussianFunction s c (x : E)) /
    gaussianMass s c (L : Set E), ?_⟩, fun x => rfl⟩
  have htsum : (∑' x : L, ENNReal.ofReal (gaussianFunction s c (x : E)) /
      gaussianMass s c (L : Set E)) = 1 := by
    simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right, ← hM_eq]
    exact ENNReal.mul_inv_cancel hM0 hMtop
  have hH : HasSum (fun x : L => ENNReal.ofReal (gaussianFunction s c (x : E)) /
      gaussianMass s c (L : Set E))
      (∑' x : L, ENNReal.ofReal (gaussianFunction s c (x : E)) /
        gaussianMass s c (L : Set E)) :=
    CompleteLattice.summable.hasSum
  rwa [htsum] at hH

end Cslib.Crypto.DiscreteGaussian
