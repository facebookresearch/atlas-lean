/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.OrliczUtility
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Directed
import Mathlib.Tactic.Positivity

/-!
# The norm dual and feasible budgets in Orlicz utility maximization

Functionals are linear maps bounded by the Luxemburg gauge. The modulus and disjointness
are expressed using their pointwise Riesz–Kantorovich formulas on positive inputs.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace OrliczUtility

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Utility}

/-- The probability-space Orlicz subspace associated to the loss part of utility.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.1.1, electronic reprint p. 10)][biagini2008orlicz]. -/
noncomputable abbrev LossSpace (P : Measure Ω) (U : Utility)
    (hU : IsOrliczYoungFunction (lossYoung U)) := Orlicz.space P (lossYoung U) hU

/-- The norm dual consists of real linear functionals bounded by a multiple of the Luxemburg
norm. Use the actual subspace of linear maps rather than an abstract type of dual variables.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.2, electronic reprint pp. 12–13)][biagini2008orlicz]. -/
noncomputable def lossDual (P : Measure Ω) (U : Utility)
    (hU : IsOrliczYoungFunction (lossYoung U)) : Submodule ℝ (LossSpace P U hU →ₗ[ℝ] ℝ) where
  carrier := {z | ∃ C : ℝ, 0 ≤ C ∧ ∀ f : LossSpace P U hU,
    |z f| ≤ C * (Orlicz.luxemburgGauge P (lossYoung U) f.val).toReal}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' := by
    rintro z w ⟨C, hC, hz⟩ ⟨D, hD, hw⟩
    refine ⟨C+D, add_nonneg hC hD, fun f => ?_⟩
    rw [LinearMap.add_apply, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hz f) (hw f))
  smul_mem' := by
    rintro c z ⟨C, hC, hz⟩
    refine ⟨|c| * C, mul_nonneg (abs_nonneg _) hC, fun f => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz f) (abs_nonneg _)

variable {hU : IsOrliczYoungFunction (lossYoung U)}

/-- The dual norm, given by the supremum over the Luxemburg unit ball. It is intrinsically
finite because the functional comes with a bound on that ball.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.2, dual norm, electronic reprint pp. 12–15)][biagini2008orlicz]. -/
noncomputable def dualNorm (z : lossDual P U hU) : ℝ≥0∞ :=
  ⨆ (f : LossSpace P U hU) (_ : Orlicz.luxemburgGauge P (lossYoung U) f.val ≤ 1),
    ENNReal.ofReal |z.val f|

/-- Every bounded linear functional has finite dual norm.

Source: derived from [Biagini and Frittelli, *A unified framework for utility maximization
problems: an Orlicz space approach* (§2.2, dual norm, pp. 12–15)][biagini2008orlicz]. -/
lemma dualNorm_lt_top (z : lossDual P U hU) : dualNorm z < ∞ := by
  obtain ⟨C, hC, hz⟩ := z.property
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))
  refine iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ((hz f).trans ?_)
  have hg : (Orlicz.luxemburgGauge P (lossYoung U) f.val).toReal ≤ 1 := by
    simpa using (ENNReal.toReal_mono ENNReal.one_ne_top hf)
  simpa using mul_le_mul_of_nonneg_left hg hC

/-- The dual modulus on the positive cone is the supremum of `|z(g)|` over `|g| ≤ f`.

Source: derived from [Biagini and Frittelli, *A unified framework for utility maximization
problems: an Orlicz space approach* (§2.2, pp. 12–13)][biagini2008orlicz]. -/
noncomputable def dualModulus (z : lossDual P U hU) (f : LossSpace P U hU) : ℝ≥0∞ :=
  ⨆ (g : LossSpace P U hU) (_ : |g.val| ≤ f.val), ENNReal.ofReal |z.val g|

/-- Order continuity of a functional: its modulus takes every nonempty downward-directed family
of positive inputs with infimum zero to a family with infimum zero. The set formulation covers
arbitrary downward-directed nets, not just sequences.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.2, the regular band, electronic reprint p. 12)][biagini2008orlicz]. -/
def IsRegular (z : lossDual P U hU) : Prop :=
  ∀ D : Set (LossSpace P U hU), D.Nonempty → DirectedOn (· ≥ ·) D →
    IsGLB D 0 → sInf (dualModulus z '' D) = 0

/-- A singular functional is lattice-disjoint from every regular functional. For each positive
`f`, the infimum across its positive splits `f-g` and `g` of the corresponding moduli is zero.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.2, formula for the dual infimum, pp. 12–13)][biagini2008orlicz]. -/
def IsSingular (z : lossDual P U hU) : Prop :=
  ∀ r : lossDual P U hU, IsRegular r → ∀ f : LossSpace P U hU, 0 ≤ f →
    (⨅ (g : LossSpace P U hU) (_ : 0 ≤ g) (_ : g ≤ f),
      dualModulus z (f - g) + dualModulus r g) = 0

/-- The decomposition of `z` into regular and singular functionals.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.2, the regular and singular bands, pp. 12–13)][biagini2008orlicz]. -/
def IsDualSplit (z r s : lossDual P U hU) : Prop := z = r + s ∧ IsRegular r ∧ IsSingular s

/-- A positive regular functional is represented by a finite positive measure absolutely
continuous with respect to `P`. Integration must be genuine for each function in the space.
The density used in the conjugate test is the Radon–Nikodym derivative of this measure.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.2, regular density, reprint p. 13)][biagini2008orlicz]. -/
def RepresentsRegularPart (Q : Measure Ω) (r : lossDual P U hU) : Prop :=
  IsFiniteMeasure Q ∧ Q ≪ P ∧ ∀ f : LossSpace P U hU,
    Integrable (fun ω => f.val ω) Q ∧ r.val f = ∫ ω, f.val ω ∂Q

/-- The cone `Cᵂ = (Kᵂ - L⁰₊) ∩ Lᵘ̂`: an element of the loss space is admitted if some
attainable terminal gain lies above it almost everywhere.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§3, definition of Cᵂ, electronic reprint p. 17)][biagini2008orlicz]. -/
def dominatedGainCone (K : Set (Ω →ₘ[P] ℝ)) : Set (LossSpace P U hU) :=
  {f | ∃ k ∈ K, f.val ≤ k}

/-- The negative polar of the dominated gain cone, taken in the norm dual of the loss space.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§3, polar cone before Eq. (17), reprint p. 18)][biagini2008orlicz]. -/
def gainPolar (K : Set (Ω →ₘ[P] ℝ)) : Set (lossDual P U hU) :=
  {Q | ∀ f ∈ dominatedGainCone (U := U) (hU := hU) K, Q.val f ≤ 0}

/-- If zero is an attainable gain, the polar functionals are nonnegative on positive positions.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§3.1, after Eq. (17), reprint p. 18)][biagini2008orlicz]. -/
lemma gainPolar_nonneg {K : Set (Ω →ₘ[P] ℝ)} (hK : 0 ∈ K)
    {Q : lossDual P U hU} (hQ : Q ∈ gainPolar K) (f : LossSpace P U hU) (hf : 0 ≤ f) :
    0 ≤ Q.val f := by
  have hle : (-f).val ≤ (0 : Ω →ₘ[P] ℝ) := by
    change -f.val ≤ 0
    apply AEEqFun.coeFn_le.mp
    filter_upwards [AEEqFun.coeFn_le.mpr (show 0 ≤ f.val from hf), AEEqFun.coeFn_neg f.val,
      AEEqFun.coeFn_zero (μ := P) (β := ℝ)] with ω hpos hneg hzero
    simpa only [hneg, hzero, Pi.neg_apply, Pi.zero_apply] using
      neg_nonpos.mpr (show 0 ≤ f.val ω from by simpa only [hzero, Pi.zero_apply] using hpos)
  have hmem : -f ∈ dominatedGainCone (U := U) (hU := hU) K := ⟨0, hK, hle⟩
  exact neg_nonpos.mp (by simpa using hQ (-f) hmem)

/-- The polar functionals with unit evaluation on the constant one function.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§3, Eq. (17), electronic reprint p. 18)][biagini2008orlicz]. -/
def normalizedGainPolar [IsProbabilityMeasure P] (K : Set (Ω →ₘ[P] ℝ)) :
    Set (lossDual P U hU) :=
  {Q | Q ∈ gainPolar K ∧ Q.val ⟨1, Orlicz.one_mem_space hU⟩ = 1}

/-- The normalized polar with a nonzero regular part and finite conjugate expectation of its
Radon–Nikodym density. The regular measure is finite but need not have total mass one.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§4, Remark 24, electronic reprint p. 22)][biagini2008orlicz]. -/
def IsFiniteConjugateDual [IsProbabilityMeasure P] (K : Set (Ω →ₘ[P] ℝ))
    (z r s : lossDual P U hU) (Q : Measure Ω) : Prop :=
  z ∈ normalizedGainPolar K ∧ IsDualSplit z r s ∧ r ≠ 0 ∧ RepresentsRegularPart Q r ∧
    extendedExpectation P (fun ω => utilityConjugate U (Q.rnDeriv P ω).toNNReal) < ⊤

/-- The enlarged primal domain: every regular dual measure integrates the terminal position,
and its expectation lies below the capital plus the dual norm of the associated singular part.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§4, Eq. (33), electronic reprint p. 24)][biagini2008orlicz]. -/
def dualBudgetSet [IsProbabilityMeasure P] (K : Set (Ω →ₘ[P] ℝ)) (x : ℝ) :
    Set (Ω →ₘ[P] ℝ) :=
  {f | ∀ z r s : lossDual P U hU, ∀ Q : Measure Ω, IsFiniteConjugateDual K z r s Q →
    Integrable (fun ω => f ω) Q ∧ (∫ ω, f ω ∂Q) ≤ x + (dualNorm s).toReal}

/-- The supremum of extended expected utility over the enlarged primal domain.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§4, display after Eq. (33), reprint p. 24)][biagini2008orlicz]. -/
noncomputable def dualBudgetValue [IsProbabilityMeasure P] (K : Set (Ω →ₘ[P] ℝ))
    (x : ℝ) : EReal :=
  ⨆ f : dualBudgetSet (U := U) (hU := hU) K x, extendedExpectation P (fun ω => U.u (f.val ω))

end OrliczUtility
