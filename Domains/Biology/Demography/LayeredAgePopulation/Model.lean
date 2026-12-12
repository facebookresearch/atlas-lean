/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.McKendrickVonFoerster
public import Domains.Biology.Epidemiology.EulerLotka
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A unidirectional age-structured cell population -/

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal Topology

@[expose] public section

namespace Domains.Biology.Demography.LayeredAgePopulation

/-- The three joint outcomes when a mother divides. The daughters need not make independent
choices; only the mean numbers of daughters enter the deterministic equation.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.1](https://arxiv.org/abs/1712.05372v1). -/
inductive DivisionOutcome where
  | bothStay
  | oneEach
  | bothAdvance
  deriving DecidableEq

/-- The parameters of a population with `n+1` layers. Age-dependent division rates are
read at nonnegative ages. Lower and upper constants record the bounds in Hypothesis 2.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.1–2.2](https://arxiv.org/abs/1712.05372v1). -/
structure Parameters (n : ℕ) where
  /-- Division hazard for each layer and age. -/
  rate : Fin (n + 1) → ℝ → ℝ
  /-- Positive lower hazard bound when admissible. -/
  lower : Fin (n + 1) → ℝ
  /-- Upper hazard bound when admissible. -/
  upper : Fin (n + 1) → ℝ
  /-- Joint probabilities of the three daughter outcomes. -/
  offspring : Fin (n + 1) → DivisionOutcome → ℝ

variable {n : ℕ} (M : Parameters n)

/-- Probability that a uniformly chosen daughter stays in the mother's layer.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.1, after (3)](https://arxiv.org/abs/1712.05372v1). -/
noncomputable def stay (j : Fin (n + 1)) : ℝ := M.offspring j .bothStay + M.offspring j .oneEach / 2

/-- Probability that a uniformly chosen daughter moves to the next layer.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.1, after (3)](https://arxiv.org/abs/1712.05372v1). -/
noncomputable def advance (j : Fin (n + 1)) : ℝ :=
  M.offspring j .bothAdvance + M.offspring j .oneEach / 2

/-- The joint daughter probabilities are nonnegative and sum to one. The last layer is
absorbing; in every other layer both mean daughter transitions have positive probability.
The hazards are continuous on the age half-line, with strictly positive lower bounds.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.1 and Hypotheses 1–2](https://arxiv.org/abs/1712.05372v1). -/
structure Admissible : Prop where
  /-- Probabilities of all outcomes are nonnegative. -/
  probability_nonneg : ∀ j o, 0 ≤ M.offspring j o
  /-- The three outcomes exhaust a division. -/
  probability_sum : ∀ j, M.offspring j .bothStay + M.offspring j .oneEach +
    M.offspring j .bothAdvance = 1
  /-- Both daughters remain in the last layer. -/
  absorbing : M.offspring (Fin.last n) .bothStay = 1
  /-- Both transitions are possible away from the last layer. -/
  interior : ∀ j, j ≠ Fin.last n → 0 < stay M j ∧ 0 < advance M j
  /-- Age continuity at each layer. -/
  continuous_rate : ∀ j, ContinuousOn (M.rate j) (Ici 0)
  /-- The division rate is bounded away from zero. -/
  lower_pos : ∀ j, 0 < M.lower j
  /-- The chosen lower and upper bounds apply on nonnegative ages. -/
  rate_bounds : ∀ j a, 0 ≤ a → M.lower j ≤ M.rate j a ∧ M.rate j a ≤ M.upper j

/-- The two one-daughter marginal probabilities are complementary.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.1, after (3)](https://arxiv.org/abs/1712.05372v1). -/
theorem stay_add_advance (hM : Admissible M) (j : Fin (n + 1)) :
    stay M j + advance M j = 1 := by
  unfold stay advance
  linarith [hM.probability_sum j]

/-- In the absorbing layer every daughter stays and none advances.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.1](https://arxiv.org/abs/1712.05372v1). -/
theorem stay_advance_last (hM : Admissible M) :
    stay M (Fin.last n) = 1 ∧ advance M (Fin.last n) = 0 := by
  have h₁ := hM.probability_nonneg (Fin.last n) .oneEach
  have h₂ := hM.probability_nonneg (Fin.last n) .bothAdvance
  have hs := hM.probability_sum (Fin.last n)
  rw [hM.absorbing] at hs
  unfold stay advance
  rw [hM.absorbing]
  constructor <;> linarith

/-- Survival through age `a` without a first division, starting at age zero.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Definition 3](https://arxiv.org/abs/1712.05372v1). -/
noncomputable def survival (j : Fin (n + 1)) (a : ℝ) : ℝ :=
  Real.exp (-∫ s in 0..a, M.rate j s)

/-- Density of the first division age, on the nonnegative age half-line.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Definition 3](https://arxiv.org/abs/1712.05372v1). -/
noncomputable def divisionDensity (j : Fin (n + 1)) (a : ℝ) : ℝ := M.rate j a * survival M j a

/-- The Laplace transform of the first-division density. The intrinsic-root predicate below
requires integrability, so Lean's totalized integral is not used as an infinite transform.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Hypothesis/Definition 4](https://arxiv.org/abs/1712.05372v1). -/
noncomputable def transform (j : Fin (n + 1)) (r : ℝ) : ℝ :=
  ∫ a in Ioi 0, Real.exp (-r * a) * divisionDensity M j a

/-- The integrable Euler–Lotka root on one layer: the expected number of resident daughters
multiplied by the discounted division density integrates to one.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Hypothesis/Definition 4](https://arxiv.org/abs/1712.05372v1). -/
def IsIntrinsicRate (j : Fin (n + 1)) (r : ℝ) : Prop :=
  IntegrableOn (fun a => Real.exp (-r * a) * divisionDensity M j a) (Ioi 0) ∧
    2 * stay M j * transform M j r = 1

/-- The source's unique maximizing layer is the leading layer; its intrinsic rate is the
Malthus parameter. Distinctness of all rates is not required for this predicate.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Hypothesis/Definition 7](https://arxiv.org/abs/1712.05372v1). -/
def IsLeading (growth : Fin (n + 1) → ℝ) (c : Fin (n + 1)) : Prop :=
  ∀ j, j ≠ c → growth j < growth c

/-- Hypothesis 9 requires the intrinsic rate to be greater than the negative lower limit
of the division hazard at large ages.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Hypothesis 9](https://arxiv.org/abs/1712.05372v1). -/
def TailRegular (growth : Fin (n + 1) → ℝ) : Prop :=
  ∀ j, -Filter.liminf (M.rate j) atTop < growth j

/-- Inflow to row layer `i` from column mother layer `j`: twice the staying probability
on the diagonal, twice the advancing probability in the next row, zero otherwise.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, (3) and (11)](https://arxiv.org/abs/1712.05372v1). -/
noncomputable def daughterMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j =>
  if i = j then 2 * stay M j else if i.val = j.val + 1 then 2 * advance M j else 0

/-- The birth form of the boundary condition: sum over the mother layers, weighting each
by its age-integrated division flux and mean number of daughters in the child layer.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, (3)](https://arxiv.org/abs/1712.05372v1). -/
noncomputable def birthBoundary (ρ : Fin (n + 1) → ℝ → ℝ → ℝ) (i : Fin (n + 1)) (t : ℝ) : ℝ :=
  ∑ j, daughterMatrix M i j * ∫ a in Ioi 0, M.rate j a * ρ j t a

/-- Age transport with the division loss and birth inflow of (3), in integrated
characteristic form. The initial data and time slices are `L¹` on the age half-line.
At the initial corner, the initial profile supplies the value; for positive times the
boundary supplies the inflow.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, (3) and §2.2](https://arxiv.org/abs/1712.05372v1).

The integrated characteristic form is derived here from the transport equation. -/
def IsSolution (initial : Fin (n + 1) → ℝ → ℝ) (ρ : Fin (n + 1) → ℝ → ℝ → ℝ) : Prop :=
  (∀ j, IntegrableOn (initial j) (Ioi 0)) ∧
  (∀ j t, 0 ≤ t → IntegrableOn (ρ j t) (Ioi 0)) ∧
  ∀ T ≥ (0 : ℝ), ∀ j, Domains.Biology.Epidemiology.McKendrickVonFoerster.IsSolution T
    (fun t a => -M.rate j a * ρ j t a) (initial j) (birthBoundary M ρ j) (ρ j)

/-- The discounted birth matrix for the age-zero eigenvector, with the lifetime transform
of the mother layer in each column.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, (11)](https://arxiv.org/abs/1712.05372v1). -/
noncomputable def renewalMatrix (r : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j =>
  daughterMatrix M i j * transform M j r

/-- The homogeneous matrix in the age-zero equations `C(r) v = 0`. Writing the positive
inflow of (11) on the left makes the subdiagonal negative.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §3.1, (11) and subsequent matrix](https://arxiv.org/abs/1712.05372v1).

This sign uses the boundary recurrence rather than the off-diagonal sign printed in the matrix. -/
noncomputable def characteristicMatrix (r : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  1 - renewalMatrix M r

/-- The boundary determinant factors into the isolated-layer Euler–Lotka expressions.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §3.1, immediately after (11)](https://arxiv.org/abs/1712.05372v1). -/
theorem det_characteristic (r : ℝ) : (characteristicMatrix M r).det =
    ∏ j, (1 - 2 * stay M j * transform M j r) := by
  have h : (characteristicMatrix M r).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hn : i ≠ j := hij.ne
    have hn' : i.val ≠ j.val + 1 := fun h => by
      change i.val < j.val at hij
      omega
    simp [characteristicMatrix, renewalMatrix, daughterMatrix, hn, hn']
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp [characteristicMatrix, renewalMatrix, daughterMatrix]

/-- The age-zero characteristic matrix is singular exactly at an intrinsic growth rate
of at least one layer, provided the transforms at the candidate rate are finite.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §3.1, after (11)](https://arxiv.org/abs/1712.05372v1). -/
theorem det_characteristic_eq_zero_iff (r : ℝ)
    (hi : ∀ j, IntegrableOn (fun a => Real.exp (-r * a) * divisionDensity M j a) (Ioi 0)) :
    (characteristicMatrix M r).det = 0 ↔ ∃ j, IsIntrinsicRate M j r := by
  rw [det_characteristic, Finset.prod_eq_zero_iff]
  simp only [sub_eq_zero]
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, hi j, h.symm⟩,
    fun ⟨j, _, h⟩ => ⟨j, Finset.mem_univ j, h.symm⟩⟩

/-- Discounted survival profile for the right eigenfunction on each layer.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, (10)](https://arxiv.org/abs/1712.05372v1). -/
noncomputable def modeProfile (r : ℝ) (v : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (a : ℝ) : ℝ :=
  v j * Real.exp (-r * a) * survival M j a

/-- The birth condition for the exponential age profile is exactly the homogeneous
characteristic system for its age-zero coefficients.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, (10)–(11)](https://arxiv.org/abs/1712.05372v1). -/
theorem mode_boundary_iff (r : ℝ) (v : Fin (n + 1) → ℝ) :
    (∀ i, v i = birthBoundary M (fun j _ a => modeProfile M r v j a) i 0) ↔
      characteristicMatrix M r *ᵥ v = 0 := by
  have key (j : Fin (n + 1)) :
      (∫ a in Ioi 0, M.rate j a * modeProfile M r v j a) = v j * transform M j r := by
    rw [transform, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun a => by unfold modeProfile divisionDensity; ring
  have hb (i : Fin (n + 1)) :
      birthBoundary M (fun j _ a => modeProfile M r v j a) i 0 = (renewalMatrix M r *ᵥ v) i := by
    simp only [birthBoundary, key, Matrix.mulVec, dotProduct, renewalMatrix]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hb, characteristicMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, funext_iff,
    Pi.sub_apply, Pi.zero_apply, sub_eq_zero]

end Domains.Biology.Demography.LayeredAgePopulation
