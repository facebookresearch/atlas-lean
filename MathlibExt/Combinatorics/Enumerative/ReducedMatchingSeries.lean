/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.Combinatorics.Enumerative.ReducedMatchingShapes
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Ordinary series for reduced matching shapes

The outer degree counts pairs for matchings and shapes, but individual vertices
for the image at fixed ambient length. The marker is polynomial, so setting it
to one involves a finite sum in each outer degree, not evaluating a formal
power series outside its domain of substitution.

Reference: Reidys and Wang, J. Comput. Biol. 17 (2010), 1575–1590,
§§2–3, doi:10.1089/cmb.2010.0006.
-/

namespace ReducedMatchingShape

open PowerSeries
open scoped BigOperators

noncomputable section

/-- Ordinary series, with no factorial or change of index. -/
def ordinary (a : ℕ → ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ)

/-- The coefficient of outer degree `n` marks the number of short arcs by `u`.
There can be at most `n` short arcs on `2n` vertices. -/
def marked (a : ℕ → ℕ → ℕ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (a n m : ℚ)

/-- Extracting a marked coefficient recovers the cardinality at `(n,m)`;
outside the triangular range it vanishes. -/
theorem coeff_marked (a : ℕ → ℕ → ℕ) (n m : ℕ) :
    (PowerSeries.coeff n (marked a)).coeff m = if m ≤ n then (a n m : ℚ) else 0 := by
  classical
  simp [marked, Polynomial.coeff_monomial, Finsupp.single_apply]

/-- The marker is constant in the outer (size) variable. -/
def marker : PowerSeries (Polynomial ℚ) := PowerSeries.C Polynomial.X

/-- Reciprocal of `1 + 2t - tu` in the outer variable when `t(0) = 0`.
The coefficient ring need not be a field. -/
def denomInv {R : Type*} [CommRing R] (t u : PowerSeries R) : PowerSeries R :=
  (1 + 2 * t - t * u).invOfUnit 1

theorem denom_mul_denomInv {R : Type*} [CommRing R] {t : PowerSeries R}
    (ht : constantCoeff t = 0) (u : PowerSeries R) :
    (1 + 2 * t - t * u) * denomInv t u = 1 := by
  apply mul_invOfUnit
  simp [ht]

/-- Formal inner series `t(1+t)/(1+2t-tu)²`. -/
def inner {R : Type*} [CommRing R] (t u : PowerSeries R) : PowerSeries R :=
  t * (1 + t) * denomInv t u ^ 2

theorem inner_hasSubst {R : Type*} [CommRing R] {t : PowerSeries R}
    (ht : constantCoeff t = 0) (u : PowerSeries R) : HasSubst (inner t u) := by
  apply HasSubst.of_constantCoeff_zero'
  simp [inner, ht]

/-- Differential finiteness: a nontrivial polynomial-coefficient homogeneous
linear differential equation, with a nonzero highest-order coefficient. -/
def IsDFinite (f : PowerSeries ℚ) : Prop :=
  ∃ (e : ℕ) (q : ℕ → Polynomial ℚ), q e ≠ 0 ∧
    ∑ j ∈ Finset.range (e + 1), (q j : PowerSeries ℚ) *
      (PowerSeries.derivative (R := ℚ))^[j] f = 0

/-- Value of an ordinary series inside its open complex convergence disc. -/
def seriesValue (f : PowerSeries ℚ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((PowerSeries.coeff n f : ℚ) : ℂ) * z ^ n

/-- A holomorphic extension across `w` agrees with the interior sum on the
intersection of a neighborhood of `w` with the open disc of radius `r`. -/
def ExtendsAcross (f : PowerSeries ℚ) (r : ℝ) (w : ℂ) : Prop :=
  ∃ (ε : ℝ) (g : ℂ → ℂ), 0 < ε ∧ DifferentiableOn ℂ g (Metric.ball w ε) ∧
    ∀ z ∈ Metric.ball w ε, ‖z‖ < r → g z = seriesValue f z

/-- The Taylor series converges throughout the open disc, extends across all
of its boundary except the positive real point `r`, and does not extend there.
In particular this is a singularity, not merely a radius of convergence. -/
def UniqueDominant (f : PowerSeries ℚ) (r : ℝ) : Prop :=
  0 < r ∧ (∀ z : ℂ, ‖z‖ < r → Summable (fun n : ℕ => ‖((PowerSeries.coeff n f : ℚ) : ℂ) * z ^ n‖)) ∧
    ∀ w : ℂ, ‖w‖ = r → (ExtendsAcross f r w ↔ w ≠ (r : ℂ))

/-- `ρ_k`; the singularity of the series indexed by pairs is its square. -/
def rho (k : ℕ) : ℝ := 1 / (2 * (k : ℝ) - 2)

/-- Positive power in the denominator of the subexponential factor. -/
def exponent (k : ℕ) : ℝ := ((k : ℝ) - 1) ^ 2 + ((k : ℝ) - 1) / 2

/-- Ratio asymptotic with an existential, strictly positive leading constant. -/
def HasShapeAsymptotic (a : ℕ → ℕ) (k : ℕ) (r : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Filter.Tendsto
    (fun n : ℕ => (a n : ℝ) / (c * (n : ℝ) ^ (-exponent k) * (r⁻¹) ^ n))
    Filter.atTop (nhds 1)

/-- Explicit root for the specialization which forgets short arcs. -/
def mu (k : ℕ) : ℝ := rho k ^ 2 / (1 - rho k ^ 2)

/-- The real denominator of the fixed-length substitution before squaring. -/
def lengthDenom (σ : ℕ) (x : ℝ) : ℝ := 1 + 2 * x ^ (2 * σ) - x ^ (2 * σ + 1)

/-- The positive real preimages of `ρ_k²`; poles are not roots. -/
def lengthRoots (k σ : ℕ) : Set ℝ :=
  {x | 0 < x ∧ lengthDenom σ x ≠ 0 ∧
    x ^ (2 * σ) * (1 + x ^ (2 * σ)) / lengthDenom σ x ^ 2 = rho k ^ 2}

/-- The least positive solution for unmarked shapes already has a closed form. -/
theorem mu_isLeast (k : ℕ) (hk : 2 ≤ k) :
    IsLeast {z : ℝ | 0 < z ∧ z / (1 + z) = rho k ^ 2} (mu k) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : 1 < 2 * (k : ℝ) - 2 := by linarith
  have hr : 0 < rho k := by unfold rho; positivity
  have hr' : rho k < 1 := (div_lt_one (by linarith : 0 < 2 * (k : ℝ) - 2)).2 hden
  have hs : 0 < 1 - rho k ^ 2 := by nlinarith [mul_pos hr (sub_pos.mpr hr')]
  have hm : 0 < mu k := div_pos (sq_pos_of_pos hr) hs
  refine ⟨⟨hm, (div_eq_iff (by linarith : 1 + mu k ≠ 0)).2 ?_⟩, ?_⟩
  · unfold mu
    field_simp [hs.ne']
    ring
  · rintro z ⟨hz, he⟩
    have he' := (div_eq_iff (by linarith : 1 + z ≠ 0)).1 he
    exact (div_le_iff₀ hs).2 (by nlinarith)

end

end ReducedMatchingShape
