/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import MathlibExt.Analysis.ODE.ComparisonBounds
import MathlibExt.Analysis.ODE.PolyhedralInvariant

/-!
# Limiting system and basic reproduction number of the multi-host, multi-stage, multi-vector model

`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.Params` and
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.Params.IsAdmissible` describe
Bichara's limiting model and its biological rate conditions.
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.hostPopulation`,
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.vectorPopulation`,
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.stageExit`, and
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.stageWeight` give its limiting
populations, exit rates, and stage residence times.
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.Infected` indexes latent hosts,
infectious host stages, and infectious vectors.
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.newInfectionMatrix` and
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.transitionMatrix` are the
new-infection and transition Jacobians in the subtraction convention.
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.vectorCycleMatrix` describes
transmission from vectors through hosts back to vectors.

The limiting system itself, in the same namespace, is the vector field `vectorField` on states
`Compartment H J n → ℝ`, built from the incidences `hostIncidence` and `vectorIncidence` and the
stage inflows `stageInflow`. `IsSolution` is a solution on `[0, ∞)`, `diseaseFreeEquilibrium` is
the disease-free equilibrium `E₀`, and `feasibleRegion` is the region `Ω` bounding the totals
`hostTotal` and `vectorTotal` by the limiting populations.

## Main results

* `WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.R0_sq_eq_spectralRadius`
  proves that the square of the next-generation basic reproduction number is the
  spectral radius of the vector cycle matrix for admissible parameters, finitely many
  nonempty host and vector species, and at least one infectious host stage.
* `vectorField_diseaseFreeEquilibrium` and `eq_diseaseFreeEquilibrium_of_vectorField_eq_zero`:
  `E₀` is an equilibrium, and the only one without latent or infectious compartments.
* `vectorField_infected_eq_mulVec`: with the susceptibles at their disease-free values, the
  infected components of the limiting system are `(newInfectionMatrix p - transitionMatrix p) *ᵥ y`.
* `diseaseFreeEquilibrium_mem_feasibleRegion`, `isCompact_feasibleRegion`,
  `IsSolution.mem_feasibleRegion` and `IsSolution.tendsto_infDist_feasibleRegion`: `Ω` contains
  `E₀`, is compact and positively invariant, and attracts every solution that starts with
  nonnegative compartments.
* `IsSolution.nonneg`: solutions that start with nonnegative compartments keep them
  nonnegative.

The proof of Lemma 2.1 computes the transition inverse on newly infected compartments, reduces
the next-generation matrix to an off-diagonal host-vector matrix, and uses spectral mapping
and the characteristic polynomials of rectangular matrix products. `Ω` and the nonnegative
orthant are polyhedra on whose active faces the vector field points inward, so Nagumo's
theorem (`MathlibExt.Analysis.ODE.mapsTo_polyhedron`) gives their positive invariance. Along a
nonnegative solution each host total satisfies `T_i' ≤ Λ_i - μ_i T_i` and each vector total
`V_j' = Λ_{v,j} - (μ_{v,j} + δ_{v,j}) V_j`, so their excesses over the limiting populations decay
exponentially (`MathlibExt.Analysis.ODE.ComparisonBounds.le_of_decay_from`); scaling each
species block by `min 1 (N / total)` gives a point of `Ω` at most the sum of these excesses away.

## References

* [D. Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*
  (§1, System (2); §2, the set Ω, the equilibrium E₀ and Lemma 2.1)][bichara2018multihost];
  published in Journal of Mathematical Analysis and Applications 475 (2019), 1532–1553,
  https://doi.org/10.1016/j.jmaa.2019.03.030.
-/

@[expose] public section

namespace WantedExt.Biology.MultiHostMultiStageMultiVectorWanted

open Matrix
open scoped BigOperators Matrix ENNReal NNReal

/-- Parameters of the host `SEIⁿR` and vector `SI` model; `B l` is host-to-vector
infectiousness at stage `l`, whereas `Bdiamond` is vector-to-host infectiousness. -/
structure Params (H J : Type*) (n : ℕ) where
  Λh : H → ℝ
  μ : H → ℝ
  ν : H → ℝ
  η : Fin n → H → ℝ
  γ : Fin n → H → ℝ
  Λv : J → ℝ
  μv : J → ℝ
  δv : J → ℝ
  A : Matrix H J ℝ
  Bdiamond : Matrix H J ℝ
  B : Fin n → Matrix H J ℝ

/-- Biological rate conditions and positive population denominators. Zero transmission,
incubation, recovery, progression, and control rates are permitted. -/
structure Params.IsAdmissible {H J : Type*} {n : ℕ} (p : Params H J n) : Prop where
  hostRecruitment_pos : ∀ i, 0 < p.Λh i
  hostMortality_pos : ∀ i, 0 < p.μ i
  incubation_nonneg : ∀ i, 0 ≤ p.ν i
  recovery_nonneg : ∀ l i, 0 ≤ p.η l i
  progression_nonneg : ∀ l i, 0 ≤ p.γ l i
  terminalProgression_zero : ∀ l i, l.val + 1 = n → p.γ l i = 0
  vectorRecruitment_pos : ∀ j, 0 < p.Λv j
  vectorMortality_nonneg : ∀ j, 0 ≤ p.μv j
  control_nonneg : ∀ j, 0 ≤ p.δv j
  vectorExit_pos : ∀ j, 0 < p.μv j + p.δv j
  biting_nonneg : ∀ i j, 0 ≤ p.A i j
  vectorToHost_nonneg : ∀ i j, 0 ≤ p.Bdiamond i j
  hostToVector_nonneg : ∀ l i j, 0 ≤ p.B l i j

/-- Limiting host populations `N_h = Λ_h / μ`. -/
noncomputable def hostPopulation {H J : Type*} {n : ℕ} (p : Params H J n) : H → ℝ :=
  fun i => p.Λh i / p.μ i

/-- Limiting vector populations `N_v = Λ_v / (μ_v + δ_v)`. -/
noncomputable def vectorPopulation {H J : Type*} {n : ℕ} (p : Params H J n) : J → ℝ :=
  fun j => p.Λv j / (p.μv j + p.δv j)

/-- Total exit rate `α_l = μ + η_l + γ_l` from an infectious host stage. -/
noncomputable def stageExit {H J : Type*} {n : ℕ} (p : Params H J n)
    (l : Fin n) (i : H) : ℝ :=
  p.μ i + p.η l i + p.γ l i

/-- Probability of reaching stage `l`, multiplied by its mean duration. The product over
earlier stages is empty, and hence equals one, at the first stage. -/
noncomputable def stageWeight {H J : Type*} {n : ℕ} (p : Params H J n)
    (l : Fin n) (i : H) : ℝ :=
  (p.ν i / (p.μ i + p.ν i)) *
    (∏ k ∈ Finset.univ.filter (fun k : Fin n => k < l), p.γ k i / stageExit p k i) /
    stageExit p l i

/-- Infected coordinates `(E, I₁, …, Iₙ, I_v)`. -/
abbrev Infected (H J : Type*) (n : ℕ) := (H ⊕ (Fin n × H)) ⊕ J

/-- New-infection Jacobian at `S = N_h`, `S_v = N_v`: vectors infect latent hosts,
and infectious host stages infect vectors. -/
noncomputable def newInfectionMatrix {H J : Type*} {n : ℕ} (p : Params H J n) :
    Matrix (Infected H J n) (Infected H J n) ℝ :=
  fun row col => match row, col with
    | .inl (.inl i), .inr j => (p.A ⊙ p.Bdiamond) i j
    | .inr j, .inl (.inr (l, i)) =>
        vectorPopulation p j * (p.A ⊙ p.B l) i j / hostPopulation p i
    | _, _ => 0

/-- Transition Jacobian in the subtraction convention `F - V`: exits have positive
diagonal entries and progression has negative entries. This is the negative of the
transition matrix displayed in Bichara's proof of Lemma 2.1. -/
noncomputable def transitionMatrix {H J : Type*} [DecidableEq H] [DecidableEq J]
    {n : ℕ} (p : Params H J n) : Matrix (Infected H J n) (Infected H J n) ℝ :=
  fun row col => match row, col with
    | .inl (.inl i), .inl (.inl k) => if i = k then p.μ i + p.ν i else 0
    | .inl (.inr (l, i)), .inl (.inl k) =>
        if l.val = 0 ∧ i = k then -p.ν i else 0
    | .inl (.inr (l, i)), .inl (.inr (s, k)) =>
        if i = k then
          if l = s then stageExit p l i
          else if l.val = s.val + 1 then -p.γ s i else 0
        else 0
    | .inr j, .inr k => if j = k then p.μv j + p.δv j else 0
    | _, _ => 0

/-- The `p × p` vector-to-vector cycle matrix in Lemma 2.1, where `p` is the number
of vector species. Its stage weights combine progression probabilities and stage durations. -/
noncomputable def vectorCycleMatrix {H J : Type*} [Fintype H] [DecidableEq H]
    [Fintype J] [DecidableEq J] {n : ℕ} (p : Params H J n) : Matrix J J ℝ :=
  diagonal (vectorPopulation p) *
    (∑ l : Fin n, (p.A ⊙ p.B l)ᵀ * diagonal (stageWeight p l)) *
    diagonal (fun i => (hostPopulation p i)⁻¹) * (p.A ⊙ p.Bdiamond) *
    diagonal (fun j => (p.μv j + p.δv j)⁻¹)

private theorem radius_pow_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : spectralRadius ℂ (M ^ 2) = (spectralRadius ℂ M) ^ 2 := by
  rw [spectralRadius_eq_of_unital, spectrum.map_pow_of_pos (𝕜 := ℂ) M (by decide),
    iSup_image, spectralRadius_eq_of_unital,
    ENNReal.iSup₂_pow_of_ne_zero _ (by decide)]
  simp only [nnNorm_pow, ENNReal.coe_pow]
private theorem mem_spectrum_mul_swap {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (A * B) ↔ z ∈ spectrum ℂ (B * A) := by
  have h := congrArg (Polynomial.eval z) (Matrix.charpoly_mul_comm' A B)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot]
  constructor
  · intro ha
    have hb : z ^ Fintype.card ι * Polynomial.eval z (B * A).charpoly = 0 := by
      rw [← h, ha, mul_zero]
    exact (mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ hz)
  · intro hb
    have ha : z ^ Fintype.card κ * Polynomial.eval z (A * B).charpoly = 0 := by
      rw [h, hb, mul_zero]
    exact (mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ hz)
private theorem radius_mul_swap {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) :
    spectralRadius ℂ (A * B) = spectralRadius ℂ (B * A) := by
  classical
  simp only [spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    by_cases h : z = 0
    · subst z; simp
    · exact le_iSup₂_of_le z ((mem_spectrum_mul_swap A B h).mp hz) le_rfl
  · refine iSup₂_le fun z hz => ?_
    by_cases h : z = 0
    · subst z; simp
    · exact le_iSup₂_of_le z ((mem_spectrum_mul_swap A B h).mpr hz) le_rfl
private theorem radius_off_diagonal {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (R : Matrix ι κ ℝ) (L : Matrix κ ι ℝ) :
    (spectralRadius ℂ ((fromBlocks 0 R L 0).map (algebraMap ℝ ℂ))) ^ 2 =
      spectralRadius ℂ ((L * R).map (algebraMap ℝ ℂ)) := by
  classical
  rw [← radius_pow_two]
  have hs : ((fromBlocks 0 R L 0).map (algebraMap ℝ ℂ)) ^ 2 =
      ((fromBlocks (R * L) 0 0 (L * R)).map (algebraMap ℝ ℂ)) := by
    rw [pow_two, ← Matrix.map_mul]
    simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero]
  rw [hs]
  have hr : spectralRadius ℂ ((R * L).map (algebraMap ℝ ℂ)) =
      spectralRadius ℂ ((L * R).map (algebraMap ℝ ℂ)) := by
    rw [Matrix.map_mul, Matrix.map_mul, radius_mul_swap]
  calc
    _ = spectralRadius ℂ ((R * L).map (algebraMap ℝ ℂ)) ⊔
        spectralRadius ℂ ((L * R).map (algebraMap ℝ ℂ)) := by
      simp only [spectralRadius_eq_of_unital,
        MathlibExt.Biology.Epidemiology.NextGenerationMatrix.mem_spectrum_fromBlocks_zero₁₂,
        iSup_or, iSup_sup_eq]
    _ = _ := by rw [hr, sup_idem]

private def coordinateStage {H J : Type*} {n : ℕ} : Infected H J n → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr (l, _)) => l.val + 1
  | .inr _ => n + 1
private theorem transition_same_stage {H J : Type*} [DecidableEq H] [DecidableEq J]
    {n : ℕ} (p : Params H J n) (row col : Infected H J n)
    (hs : coordinateStage row = coordinateStage col) (hne : row ≠ col) :
    transitionMatrix p row col = 0 := by
  rcases row with (i | ⟨l, i⟩) | j <;> rcases col with (k | ⟨s, k⟩) | k
  all_goals simp only [coordinateStage, transitionMatrix] at *
  all_goals split_ifs <;> simp_all [Fin.ext_iff]
private theorem transition_diagonal_pos {H J : Type*} [DecidableEq H] [DecidableEq J]
    {n : ℕ} (p : Params H J n) (hp : p.IsAdmissible) (row : Infected H J n) :
    0 < transitionMatrix p row row := by
  rcases row with (i | ⟨l, i⟩) | j
  · simpa [transitionMatrix] using
      add_pos_of_pos_of_nonneg (hp.hostMortality_pos i) (hp.incubation_nonneg i)
  · simpa [transitionMatrix, stageExit] using
      add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (hp.hostMortality_pos i) (hp.recovery_nonneg l i))
        (hp.progression_nonneg l i)
  · simpa [transitionMatrix] using hp.vectorExit_pos j
private theorem transition_isUnit {H J : Type*}
    [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
    {n : ℕ} (p : Params H J n) (hp : p.IsAdmissible) : IsUnit (transitionMatrix p) := by
  let b : Infected H J n → OrderDual ℕ := coordinateStage
  have ht : (transitionMatrix p).BlockTriangular b := by
    intro row col h
    change coordinateStage row < coordinateStage col at h
    rcases row with (i | ⟨l, i⟩) | j <;> rcases col with (k | ⟨s, k⟩) | k
    all_goals simp only [coordinateStage, transitionMatrix] at *
    all_goals split_ifs <;> simp_all [Fin.ext_iff]
  have hd (a : OrderDual ℕ) :
      (transitionMatrix p).toSquareBlock b a =
        diagonal (fun i => transitionMatrix p i.val i.val) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.toBlock, Matrix.diagonal]
    · have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      have hs : coordinateStage i.val = coordinateStage j.val :=
        i.property.trans j.property.symm
      simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.toBlock, Matrix.diagonal,
        hij, transition_same_stage p _ _ hs hne]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ht.det]
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  rw [hd, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact ne_of_gt (transition_diagonal_pos p hp i.val)
private theorem stageExit_pos {H J : Type*} {n : ℕ} (p : Params H J n)
    (hp : p.IsAdmissible) (l : Fin n) (i : H) : 0 < stageExit p l i :=
  add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (hp.hostMortality_pos i) (hp.recovery_nonneg l i))
    (hp.progression_nonneg l i)
private theorem stageWeight_first {H J : Type*} {n : ℕ} (p : Params H J n)
    (l : Fin n) (hl : l.val = 0) (i : H) :
    stageWeight p l i = (p.ν i / (p.μ i + p.ν i)) / stageExit p l i := by
  simp [stageWeight, Fin.lt_def, hl]
private theorem stageWeight_step {H J : Type*} {n : ℕ} (p : Params H J n)
    (hp : p.IsAdmissible) (l s : Fin n) (hs : l.val = s.val + 1) (i : H) :
    stageExit p l i * stageWeight p l i = p.γ s i * stageWeight p s i := by
  have hset : Finset.univ.filter (fun k : Fin n => k < l) =
      insert s (Finset.univ.filter (fun k : Fin n => k < s)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def]
    rw [Fin.ext_iff]
    omega
  have hn : s ∉ Finset.univ.filter (fun k : Fin n => k < s) := by simp
  simp only [stageWeight]
  rw [hset, Finset.prod_insert hn]
  have hl' := ne_of_gt (stageExit_pos p hp l i)
  simp only [div_eq_mul_inv]
  calc
    _ = (p.ν i * (p.μ i + p.ν i)⁻¹) *
        (p.γ s i * (stageExit p s i)⁻¹ *
          ∏ k ∈ Finset.univ.filter (fun k : Fin n => k < s),
            p.γ k i * (stageExit p k i)⁻¹) := by
      rw [mul_comm (stageExit p l i), mul_assoc, inv_mul_cancel₀ hl', mul_one]
    _ = _ := by ring
private noncomputable def injection {H J : Type*} [DecidableEq H] [DecidableEq J]
    {n : ℕ} : Matrix (Infected H J n) (H ⊕ J) ℝ :=
  fun row col => match row, col with
    | .inl (.inl i), .inl k => if i = k then 1 else 0
    | .inr j, .inr k => if j = k then 1 else 0
    | _, _ => 0
private noncomputable def residence {H J : Type*} [DecidableEq H] [DecidableEq J]
    {n : ℕ} (p : Params H J n) : Matrix (Infected H J n) (H ⊕ J) ℝ :=
  fun row col => match row, col with
    | .inl (.inl i), .inl k => if i = k then (p.μ i + p.ν i)⁻¹ else 0
    | .inl (.inr (l, i)), .inl k => if i = k then stageWeight p l i else 0
    | .inr j, .inr k => if j = k then (p.μv j + p.δv j)⁻¹ else 0
    | _, _ => 0
private theorem stage_balance {H J : Type*} {n : ℕ} (p : Params H J n)
    (hp : p.IsAdmissible) (l : Fin n) (i : H) :
    (if l.val = 0 then -(p.ν i * (p.μ i + p.ν i)⁻¹) else 0) +
      (∑ x : Fin n, if l = x then stageExit p l i * stageWeight p x i
        else if l.val = x.val + 1 then -(p.γ x i * stageWeight p x i) else 0) = 0 := by
  by_cases hl : l.val = 0
  · have he : stageExit p l i * stageWeight p l i = p.ν i * (p.μ i + p.ν i)⁻¹ := by
      rw [stageWeight_first p l hl]
      simp only [div_eq_mul_inv]
      rw [mul_comm (stageExit p l i), mul_assoc,
        inv_mul_cancel₀ (ne_of_gt (stageExit_pos p hp l i)), mul_one]
    simp [hl, he]
  · let s : Fin n := ⟨l.val - 1, by omega⟩
    have hs : l.val = s.val + 1 := by dsimp [s]; omega
    have hls : l ≠ s := by intro h; have := congrArg Fin.val h; omega
    have hx (x : Fin n) : l.val = x.val + 1 ↔ x = s := by
      rw [Fin.ext_iff]; omega
    have heq (x : Fin n) :
        (if l = x then stageExit p l i * stageWeight p x i
          else if l.val = x.val + 1 then -(p.γ x i * stageWeight p x i) else 0) =
        (if x = l then stageExit p l i * stageWeight p l i else 0) +
          (if x = s then -(p.γ s i * stageWeight p s i) else 0) := by
      by_cases hxl : x = l
      · subst x; simp [hls]
      · simp [hxl, Ne.symm hxl, hx]
        split_ifs with hxs
        · subst x; rfl
        · rfl
    simp_rw [heq]
    simp [hl, Finset.sum_add_distrib, stageWeight_step p hp l s hs i]
private theorem transition_mul_residence {H J : Type*}
    [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
    {n : ℕ} (p : Params H J n) (hp : p.IsAdmissible) :
    transitionMatrix p * residence p = injection := by
  ext row col
  rcases row with (i | ⟨l, i⟩) | j <;> rcases col with k | k
  all_goals simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    transitionMatrix, residence, injection, ite_mul, mul_ite]
  · by_cases hik : i = k
    · subst k
      simp [mul_inv_cancel₀ (ne_of_gt
        (add_pos_of_pos_of_nonneg (hp.hostMortality_pos i) (hp.incubation_nonneg i)))]
    · simp [hik]
  · by_cases hik : i = k
    · subst k; simpa using stage_balance p hp l i
    · simp [hik]
  · by_cases hjk : j = k
    · subst k; simp [mul_inv_cancel₀ (ne_of_gt (hp.vectorExit_pos j))]
    · simp [hjk]
private theorem inv_mul_injection {H J : Type*}
    [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
    {n : ℕ} (p : Params H J n) (hp : p.IsAdmissible) :
    (transitionMatrix p)⁻¹ * injection = residence p := by
  rw [← transition_mul_residence p hp, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (transition_isUnit p hp)),
    Matrix.one_mul]
private noncomputable def infectionRows {H J : Type*} {n : ℕ} (p : Params H J n) :
    Matrix (H ⊕ J) (Infected H J n) ℝ :=
  fun row col => match row, col with
    | .inl i, .inr j => (p.A ⊙ p.Bdiamond) i j
    | .inr j, .inl (.inr (l, i)) =>
        vectorPopulation p j * (p.A ⊙ p.B l) i j / hostPopulation p i
    | _, _ => 0
private theorem injection_mul_infectionRows {H J : Type*}
    [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
    {n : ℕ} (p : Params H J n) : injection * infectionRows p = newInfectionMatrix p := by
  ext row col
  rcases row with (i | ⟨l, i⟩) | j <;> rcases col with (k | ⟨s, k⟩) | k
  all_goals simp [Matrix.mul_apply, Fintype.sum_sum_type, injection, infectionRows,
    newInfectionMatrix, ite_mul]
private noncomputable def cycleLeft {H J : Type*} {n : ℕ} (p : Params H J n) :
    Matrix J H ℝ :=
  fun j i => ∑ l : Fin n,
    vectorPopulation p j * (p.A ⊙ p.B l) i j / hostPopulation p i * stageWeight p l i
private noncomputable def cycleRight {H J : Type*} {n : ℕ} (p : Params H J n) :
    Matrix H J ℝ :=
  fun i j => (p.A ⊙ p.Bdiamond) i j * (p.μv j + p.δv j)⁻¹
private theorem infectionRows_mul_residence {H J : Type*}
    [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
    {n : ℕ} (p : Params H J n) :
    infectionRows p * residence p = fromBlocks 0 (cycleRight p) (cycleLeft p) 0 := by
  ext row col
  rcases row with i | j <;> rcases col with k | k
  all_goals simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    infectionRows, residence, cycleLeft, cycleRight, Matrix.fromBlocks, mul_ite]
private theorem cycleLeft_mul_cycleRight {H J : Type*}
    [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
    {n : ℕ} (p : Params H J n) : cycleLeft p * cycleRight p = vectorCycleMatrix p := by
  have hL : cycleLeft p = diagonal (vectorPopulation p) *
      (∑ l : Fin n, (p.A ⊙ p.B l)ᵀ * diagonal (stageWeight p l)) *
      diagonal (fun i => (hostPopulation p i)⁻¹) := by
    ext j i
    simp only [cycleLeft, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sum_apply,
      Matrix.transpose_apply]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l hl
    simp only [div_eq_mul_inv]
    ring
  have hR : cycleRight p = (p.A ⊙ p.Bdiamond) *
      diagonal (fun j => (p.μv j + p.δv j)⁻¹) := by
    ext i j
    simp [cycleRight, Matrix.mul_diagonal]
  rw [hL, hR, vectorCycleMatrix]
  simp only [Matrix.mul_assoc]

/-- **Bichara's Lemma 2.1.** For finitely many nonempty host and vector species and
at least one infectious host stage, the square of the next-generation basic reproduction
number equals the spectral radius of `vectorCycleMatrix p`.

The limiting totals are `Λ_h / μ` and `Λ_v / (μ_v + δ_v)`. The stage-`l` weight is
`ν / (μ + ν) * (∏ k < l, γ_k / α_k) / α_l`, equivalently the source's ratio of the
products `ν * ∏ k < l, γ_k` and `(μ + ν) * ∏ k ≤ l, α_k`. Here `α_k = μ + η_k + γ_k`,
and progression out of the terminal stage vanishes. `IsAdmissible` makes explicit the
nonnegative biological rates and strictly positive population and exit denominators implicit
in the limiting model; no irreducibility is required. The right-hand matrix is complexified
and its spectral radius converted to `ℝ`, matching the existing definition of `R0`.

Sources: Derdei Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*,
arXiv:1807.02918 (2018), Section 1 (model), Section 2, Lemma 2.1,
https://doi.org/10.48550/arXiv.1807.02918; published in Journal of Mathematical Analysis and
Applications 475 (2019), 1532–1553, https://doi.org/10.1016/j.jmaa.2019.03.030. -/
public theorem R0_sq_eq_spectralRadius
    {H J : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    [Fintype J] [DecidableEq J] [Nonempty J]
    {n : ℕ} (hn : 0 < n) (p : Params H J n) (hp : p.IsAdmissible) :
    (MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
      (newInfectionMatrix p) (transitionMatrix p)) ^ 2 =
      (spectralRadius ℂ ((vectorCycleMatrix p).map (algebraMap ℝ ℂ))).toReal
    := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hρ : spectralRadius ℂ
      ((newInfectionMatrix p * (transitionMatrix p)⁻¹).map (algebraMap ℝ ℂ)) =
      spectralRadius ℂ
        ((fromBlocks 0 (cycleRight p) (cycleLeft p) 0).map (algebraMap ℝ ℂ)) := by
    rw [← injection_mul_infectionRows p, Matrix.mul_assoc, Matrix.map_mul,
      radius_mul_swap, ← Matrix.map_mul, Matrix.mul_assoc, inv_mul_injection p hp,
      infectionRows_mul_residence p]
  unfold MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
  rw [← ENNReal.toReal_pow, hρ]
  apply congrArg ENNReal.toReal
  rw [radius_off_diagonal, cycleLeft_mul_cycleRight p]

/-! ### The limiting system and its region `Ω` -/

-- Compartments of the limiting system: susceptible hosts `S_i` (`.inl (.inl i)`), susceptible
-- vectors `S_{v,j}` (`.inl (.inr j)`), then the infected compartments `Infected H J n`: latent
-- hosts `E_i`, infectious hosts `I_{l,i}` and infectious vectors `I_{v,j}`.
abbrev Compartment (H J : Type*) (n : ℕ) := (H ⊕ J) ⊕ Infected H J n

section LimitingSystem

variable {H J : Type*} {n : ℕ}

-- New infections of host species `i`: `S_i / N_i * ∑ j, a_{i,j} β⋄_{i,j} I_{v,j}`.
noncomputable def hostIncidence [Fintype J] (p : Params H J n) (x : Compartment H J n → ℝ)
    (i : H) : ℝ :=
  x (.inl (.inl i)) / hostPopulation p i * ∑ j, (p.A ⊙ p.Bdiamond) i j * x (.inr (.inr j))

-- New infections of vector species `j`: `S_{v,j} * ∑ l, ∑ i, a_{i,j} β^i_{l,j} I_{l,i} / N_i`.
noncomputable def vectorIncidence [Fintype H] (p : Params H J n) (x : Compartment H J n → ℝ)
    (j : J) : ℝ :=
  x (.inl (.inr j)) *
    ∑ l, ∑ i, (p.A ⊙ p.B l) i j * x (.inr (.inl (.inr (l, i)))) / hostPopulation p i

-- Inflow into infectious stage `l` of host species `i`: `ν_i E_i` into the first stage (`l = 0`)
-- and `γ_{l-1,i} I_{l-1,i}` from the previous stage into a later one.
noncomputable def stageInflow (p : Params H J n) (x : Compartment H J n → ℝ) (l : Fin n)
    (i : H) : ℝ :=
  if l.val = 0 then p.ν i * x (.inr (.inl (.inl i)))
  else p.γ ⟨l.val - 1, (Nat.sub_le _ _).trans_lt l.isLt⟩ i *
    x (.inr (.inl (.inr (⟨l.val - 1, (Nat.sub_le _ _).trans_lt l.isLt⟩, i))))

/-- **Limiting system of the multi-host, multi-stage, multi-vector model.** The right-hand side
of the limiting system of the multi-host, multi-stage, multi-vector $SEI^nR$–$SI$ model. A state
gives a real value to each compartment: the susceptible hosts $S_i$, latent hosts $E_i$ and
infectious hosts $I_{l,i}$ at each of the $n$ stages $l$ of every host species $i$, and the
susceptible vectors $S_{v,j}$ and infectious vectors $I_{v,j}$ of every vector species $j$. With
the limiting populations $N_i = \Lambda_i/\mu_i$ and
$N_{v,j} = \Lambda_{v,j}/(\mu_{v,j} + \delta_{v,j})$, the host incidence
$\lambda_i = \frac{S_i}{N_i}\sum_j a_{i,j}\beta^\diamond_{i,j} I_{v,j}$, the vector incidence
$\lambda_{v,j} = S_{v,j}\sum_l \sum_i a_{i,j}\beta^i_{l,j} I_{l,i}/N_i$ and the stage exit rates
$\alpha_{l,i} = \mu_i + \eta_{l,i} + \gamma_{l,i}$, the components are

* $S_i' = \Lambda_i - \lambda_i - \mu_i S_i$ and $E_i' = \lambda_i - (\mu_i + \nu_i) E_i$;
* $I_{l,i}' = \nu_i E_i - \alpha_{l,i} I_{l,i}$ at the first stage $l$, and
  $I_{l,i}' = \gamma_{l-1,i} I_{l-1,i} - \alpha_{l,i} I_{l,i}$ at every later stage $l$, with
  $l - 1$ the stage before it;
* $S_{v,j}' = \Lambda_{v,j} - \lambda_{v,j} - (\mu_{v,j} + \delta_{v,j}) S_{v,j}$ and
  $I_{v,j}' = \lambda_{v,j} - (\mu_{v,j} + \delta_{v,j}) I_{v,j}$.

A division by zero is read as $0$. Recovered hosts enter none of these equations, and the state
does not track them.

Source: [D. Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*
(§1, System (2))][bichara2018multihost]. -/
noncomputable def vectorField [Fintype H] [Fintype J] (p : Params H J n)
    (x : Compartment H J n → ℝ) : Compartment H J n → ℝ
  | .inl (.inl i) => p.Λh i - hostIncidence p x i - p.μ i * x (.inl (.inl i))
  | .inl (.inr j) =>
      p.Λv j - vectorIncidence p x j - (p.μv j + p.δv j) * x (.inl (.inr j))
  | .inr (.inl (.inl i)) => hostIncidence p x i - (p.μ i + p.ν i) * x (.inr (.inl (.inl i)))
  | .inr (.inl (.inr (l, i))) =>
      stageInflow p x l i - stageExit p l i * x (.inr (.inl (.inr (l, i))))
  | .inr (.inr j) => vectorIncidence p x j - (p.μv j + p.δv j) * x (.inr (.inr j))

/-- **Solution of the multi-host, multi-stage, multi-vector limiting system.** A trajectory
$t \mapsto x(t)$ of states whose derivative at every time $t \ge 0$ is the limiting system
`vectorField p` at $x(t)$, the derivative taken within $[0, \infty)$, so that it is a right
derivative at $t = 0$. No sign or bound is imposed on the trajectory.

Source: [D. Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*
(§1, System (2))][bichara2018multihost]. -/
def IsSolution [Fintype H] [Fintype J] (p : Params H J n) (x : ℝ → Compartment H J n → ℝ) :
    Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt x (vectorField p (x t)) (Set.Ici 0) t

/-- **Disease-free equilibrium of the multi-host, multi-stage, multi-vector model.** The state
$E_0$ with susceptible hosts $S_i = N_i = \Lambda_i/\mu_i$, susceptible vectors
$S_{v,j} = N_{v,j} = \Lambda_{v,j}/(\mu_{v,j} + \delta_{v,j})$, and no latent hosts, infectious
hosts or infectious vectors. A division by zero is read as $0$.

Source: [D. Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*
(§2, the equilibrium E₀)][bichara2018multihost]. -/
noncomputable def diseaseFreeEquilibrium (p : Params H J n) : Compartment H J n → ℝ
  | .inl (.inl i) => hostPopulation p i
  | .inl (.inr j) => vectorPopulation p j
  | .inr _ => 0

-- The total `S_i + E_i + ∑ l, I_{l,i}` of host species `i` in the limiting system.
def hostTotal (x : Compartment H J n → ℝ) (i : H) : ℝ :=
  x (.inl (.inl i)) + x (.inr (.inl (.inl i))) + ∑ l, x (.inr (.inl (.inr (l, i))))

-- The total `S_{v,j} + I_{v,j}` of vector species `j`.
def vectorTotal (x : Compartment H J n → ℝ) (j : J) : ℝ :=
  x (.inl (.inr j)) + x (.inr (.inr j))

/-- **Feasible region of the multi-host, multi-stage, multi-vector model.** The region $\Omega$
of the states whose compartments are all nonnegative, with host totals
$S_i + E_i + \sum_l I_{l,i} \le N_i = \Lambda_i/\mu_i$ and vector totals
$S_{v,j} + I_{v,j} \le N_{v,j} = \Lambda_{v,j}/(\mu_{v,j} + \delta_{v,j})$, a division by zero
read as $0$.

Source: [D. Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*
(§2, the set Ω)][bichara2018multihost]. -/
def feasibleRegion (p : Params H J n) : Set (Compartment H J n → ℝ) :=
  {x | (∀ c, 0 ≤ x c) ∧ (∀ i, hostTotal x i ≤ hostPopulation p i) ∧
    ∀ j, vectorTotal x j ≤ vectorPopulation p j}

private theorem hostPopulation_pos {p : Params H J n} (hp : p.IsAdmissible) (i : H) :
    0 < hostPopulation p i :=
  div_pos (hp.hostRecruitment_pos i) (hp.hostMortality_pos i)

private theorem vectorPopulation_pos {p : Params H J n} (hp : p.IsAdmissible) (j : J) :
    0 < vectorPopulation p j :=
  div_pos (hp.vectorRecruitment_pos j) (hp.vectorExit_pos j)

private theorem mortality_mul_hostPopulation {p : Params H J n} (hp : p.IsAdmissible) (i : H) :
    p.μ i * hostPopulation p i = p.Λh i := by
  rw [hostPopulation]
  field_simp [(hp.hostMortality_pos i).ne']

private theorem exit_mul_vectorPopulation {p : Params H J n} (hp : p.IsAdmissible) (j : J) :
    (p.μv j + p.δv j) * vectorPopulation p j = p.Λv j := by
  rw [vectorPopulation]
  field_simp [(hp.vectorExit_pos j).ne']

/-- **`E₀` is an equilibrium.** For admissible parameters, every component of the limiting
system (2) vanishes at the disease-free equilibrium: `vectorField p (diseaseFreeEquilibrium p) = 0`.

Source: [D. Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*
(§2, the equilibrium E₀)][bichara2018multihost]. -/
theorem vectorField_diseaseFreeEquilibrium [Fintype H] [Fintype J] {p : Params H J n}
    (hp : p.IsAdmissible) : vectorField p (diseaseFreeEquilibrium p) = 0 := by
  funext c
  rcases c with (i | j) | ((i | ⟨l, i⟩) | j)
  · simp [vectorField, hostIncidence, diseaseFreeEquilibrium, mortality_mul_hostPopulation hp]
  · simp [vectorField, vectorIncidence, diseaseFreeEquilibrium, exit_mul_vectorPopulation hp]
  · simp [vectorField, hostIncidence, diseaseFreeEquilibrium]
  · simp only [vectorField, stageInflow, diseaseFreeEquilibrium]
    split_ifs <;> simp
  · simp [vectorField, vectorIncidence, diseaseFreeEquilibrium]

/-- **`E₀` is the only infection-free equilibrium.** For admissible parameters, a state whose
latent, infectious host and infectious vector compartments all vanish, and at which every
component of the limiting system (2) vanishes, is the disease-free equilibrium.

Source: [D. Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*
(§2, the equilibrium E₀)][bichara2018multihost]. -/
theorem eq_diseaseFreeEquilibrium_of_vectorField_eq_zero [Fintype H] [Fintype J]
    {p : Params H J n} (hp : p.IsAdmissible) {x : Compartment H J n → ℝ}
    (hinf : ∀ c : Infected H J n, x (.inr c) = 0) (hx : vectorField p x = 0) :
    x = diseaseFreeEquilibrium p := by
  funext c
  rcases c with (i | j) | c
  · have h := congrFun hx (.inl (.inl i))
    simp only [vectorField, hostIncidence, hinf, mul_zero, Finset.sum_const_zero,
      sub_zero, Pi.zero_apply] at h
    have hm := (hp.hostMortality_pos i).ne'
    simp only [diseaseFreeEquilibrium, hostPopulation]
    field_simp
    linarith
  · have h := congrFun hx (.inl (.inr j))
    simp only [vectorField, vectorIncidence, hinf, mul_zero, zero_div, Finset.sum_const_zero,
      sub_zero, Pi.zero_apply] at h
    have hm := (hp.vectorExit_pos j).ne'
    simp only [diseaseFreeEquilibrium, vectorPopulation]
    field_simp
    linarith
  · simp [diseaseFreeEquilibrium, hinf c]

/-- **`E₀` lies in `Ω`.** For admissible parameters, the disease-free equilibrium belongs to
`feasibleRegion p`.

Source: [D. Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*
(§2, the set Ω and the equilibrium E₀)][bichara2018multihost]. -/
theorem diseaseFreeEquilibrium_mem_feasibleRegion {p : Params H J n} (hp : p.IsAdmissible) :
    diseaseFreeEquilibrium p ∈ feasibleRegion p := by
  refine ⟨fun c => ?_, fun i => ?_, fun j => ?_⟩
  · rcases c with (i | j) | c
    · exact (hostPopulation_pos hp i).le
    · exact (vectorPopulation_pos hp j).le
    · exact le_rfl
  · simp [hostTotal, diseaseFreeEquilibrium]
  · simp [vectorTotal, diseaseFreeEquilibrium]

/-- **The infected subsystem at disease-free susceptibles is `F - V`.** For admissible
parameters, at the state with susceptible hosts `S_i = N_i = Λ_i / μ_i`, susceptible vectors
`S_{v,j} = N_{v,j} = Λ_{v,j} / (μ_{v,j} + δ_{v,j})` and infected compartments `y`, the latent,
infectious host and infectious vector components of the limiting system (2) are the entries of
`(newInfectionMatrix p - transitionMatrix p) *ᵥ y`. The source's proof of Lemma 2.1 splits the
infected subsystem, linearised at the disease-free equilibrium, into these new-infection and
transition matrices.

Source: [D. Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*
(§2, proof of Lemma 2.1)][bichara2018multihost]. -/
theorem vectorField_infected_eq_mulVec [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
    {p : Params H J n} (hp : p.IsAdmissible) (y : Infected H J n → ℝ) (c : Infected H J n) :
    vectorField p (Sum.elim (fun s => diseaseFreeEquilibrium p (.inl s)) y) (.inr c) =
      ((newInfectionMatrix p - transitionMatrix p) *ᵥ y) c := by
  have hN (i : H) : hostPopulation p i ≠ 0 := (hostPopulation_pos hp i).ne'
  rcases c with (i | ⟨l, i⟩) | j
  · simp only [vectorField, hostIncidence, Sum.elim_inl, Sum.elim_inr, diseaseFreeEquilibrium,
      div_self (hN i), one_mul]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, newInfectionMatrix, transitionMatrix,
      Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  · simp only [vectorField, stageInflow, Sum.elim_inr]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Matrix.sub_apply, newInfectionMatrix, transitionMatrix, zero_mul, zero_sub, ite_mul,
      neg_mul]
    have h1 : (∑ k : H, -if (l : ℕ) = 0 ∧ i = k then -(p.ν i * y (.inl (.inl k))) else 0) =
        if (l : ℕ) = 0 then p.ν i * y (.inl (.inl i)) else 0 := by
      split_ifs with hl <;> simp [hl]
    have h2 (s : Fin n) : (∑ k : H, -if i = k then
          (if l = s then stageExit p l i * y (.inl (.inr (s, k)))
          else if (l : ℕ) = s + 1 then -(p.γ s i * y (.inl (.inr (s, k)))) else 0) else 0) =
        -((if l = s then stageExit p l i * y (.inl (.inr (s, i))) else 0) +
          (if (l : ℕ) = s + 1 then -(p.γ s i * y (.inl (.inr (s, i)))) else 0)) := by
      by_cases hs : l = s
      · subst hs
        simp
      · simp [hs]
    have h3 : (∑ s : Fin n, if (l : ℕ) = s + 1 then -(p.γ s i * y (.inl (.inr (s, i)))) else 0) =
        if (l : ℕ) = 0 then 0 else
          -(p.γ ⟨(l : ℕ) - 1, (Nat.sub_le _ _).trans_lt l.isLt⟩ i *
            y (.inl (.inr (⟨(l : ℕ) - 1, (Nat.sub_le _ _).trans_lt l.isLt⟩, i)))) := by
      split_ifs with hl
      · refine Finset.sum_eq_zero fun s _ => ?_
        rw [ite_eq_right_iff]
        omega
      · rw [Finset.sum_eq_single ⟨(l : ℕ) - 1, (Nat.sub_le _ _).trans_lt l.isLt⟩]
        · rw [ite_eq_left_iff]
          intro h
          exact absurd (by simp only; omega) h
        · intro s _ hs
          rw [ite_eq_right_iff]
          intro h
          exact absurd (Fin.ext (by simp only; omega)) hs
        · simp
    rw [h1, Finset.sum_congr rfl fun s _ => h2 s, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, h3]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, neg_zero, Finset.sum_const_zero,
      add_zero]
    split_ifs <;> ring
  · simp only [vectorField, vectorIncidence, Sum.elim_inl, Sum.elim_inr, diseaseFreeEquilibrium]
    simp only [hadamard_apply, mul_div_assoc, Finset.mul_sum, mulVec, dotProduct,
      Matrix.sub_apply, newInfectionMatrix, transitionMatrix, sub_mul, Finset.sum_sub_distrib,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, Fintype.sum_prod_type, zero_add,
      add_zero, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_left_inj]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    ring

/-! #### `Ω` as a polyhedron -/

private noncomputable def hostTotalCLM (i : H) : (Compartment H J n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (.inl (.inl i)) + ContinuousLinearMap.proj (.inr (.inl (.inl i))) +
    ∑ l : Fin n, ContinuousLinearMap.proj (.inr (.inl (.inr (l, i))))

private theorem hostTotalCLM_apply (i : H) (x : Compartment H J n → ℝ) :
    hostTotalCLM i x = hostTotal x i := by
  simp [hostTotalCLM, hostTotal]

private noncomputable def vectorTotalCLM (j : J) : (Compartment H J n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (.inl (.inr j)) + ContinuousLinearMap.proj (.inr (.inr j))

private theorem vectorTotalCLM_apply (j : J) (x : Compartment H J n → ℝ) :
    vectorTotalCLM j x = vectorTotal x j := by
  simp [vectorTotalCLM, vectorTotal]

-- The inequalities `-x c ≤ 0`, `hostTotal x i ≤ N_i` and `vectorTotal x j ≤ N_{v,j}` of `Ω`.
private noncomputable def constraint :
    Compartment H J n ⊕ (H ⊕ J) → (Compartment H J n → ℝ) →L[ℝ] ℝ
  | .inl c => -ContinuousLinearMap.proj c
  | .inr (.inl i) => hostTotalCLM i
  | .inr (.inr j) => vectorTotalCLM j

private noncomputable def bound (p : Params H J n) : Compartment H J n ⊕ (H ⊕ J) → ℝ
  | .inl _ => 0
  | .inr (.inl i) => hostPopulation p i
  | .inr (.inr j) => vectorPopulation p j

private theorem feasibleRegion_eq_polyhedron [Fintype H] [Fintype J] (p : Params H J n) :
    feasibleRegion p = MathlibExt.Analysis.ODE.polyhedron constraint (bound p) := by
  ext x
  simp [feasibleRegion, MathlibExt.Analysis.ODE.polyhedron, Sum.forall, constraint, bound,
    hostTotalCLM_apply, vectorTotalCLM_apply]

private theorem orthant_eq_polyhedron [Fintype H] [Fintype J] :
    {x : Compartment H J n → ℝ | ∀ c, 0 ≤ x c} = MathlibExt.Analysis.ODE.polyhedron
      (fun c => -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Compartment H J n => ℝ) c) 0 := by
  ext x
  simp [MathlibExt.Analysis.ODE.polyhedron]

/-! #### The vector field on the faces of `Ω` -/

private theorem hostIncidence_nonneg [Fintype J] {p : Params H J n} (hp : p.IsAdmissible)
    {x : Compartment H J n → ℝ} (hx : ∀ c, 0 ≤ x c) (i : H) : 0 ≤ hostIncidence p x i :=
  mul_nonneg (div_nonneg (hx _) (hostPopulation_pos hp i).le) <| Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hp.biting_nonneg i j) (hp.vectorToHost_nonneg i j)) (hx _)

private theorem vectorIncidence_nonneg [Fintype H] {p : Params H J n} (hp : p.IsAdmissible)
    {x : Compartment H J n → ℝ} (hx : ∀ c, 0 ≤ x c) (j : J) : 0 ≤ vectorIncidence p x j :=
  mul_nonneg (hx _) <| Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ =>
    div_nonneg (mul_nonneg (mul_nonneg (hp.biting_nonneg i j) (hp.hostToVector_nonneg l i j))
      (hx _)) (hostPopulation_pos hp i).le

private theorem stageInflow_nonneg {p : Params H J n} (hp : p.IsAdmissible)
    {x : Compartment H J n → ℝ} (hx : ∀ c, 0 ≤ x c) (l : Fin n) (i : H) :
    0 ≤ stageInflow p x l i := by
  unfold stageInflow
  split_ifs
  · exact mul_nonneg (hp.incubation_nonneg i) (hx _)
  · exact mul_nonneg (hp.progression_nonneg _ i) (hx _)

private theorem vectorField_nonneg_of_eq_zero [Fintype H] [Fintype J] {p : Params H J n}
    (hp : p.IsAdmissible) {x : Compartment H J n → ℝ} (hx : ∀ c, 0 ≤ x c)
    {c : Compartment H J n} (hc : x c = 0) : 0 ≤ vectorField p x c := by
  rcases c with (i | j) | ((i | ⟨l, i⟩) | j)
  · simp only [vectorField, hostIncidence, hc, zero_div, zero_mul, mul_zero, sub_zero]
    exact (hp.hostRecruitment_pos i).le
  · simp only [vectorField, vectorIncidence, hc, zero_mul, mul_zero, sub_zero]
    exact (hp.vectorRecruitment_pos j).le
  · simp only [vectorField, hc, mul_zero, sub_zero]
    exact hostIncidence_nonneg hp hx i
  · simp only [vectorField, hc, mul_zero, sub_zero]
    exact stageInflow_nonneg hp hx l i
  · simp only [vectorField, hc, mul_zero, sub_zero]
    exact vectorIncidence_nonneg hp hx j

private theorem sum_stageInflow_le {p : Params H J n} (hp : p.IsAdmissible)
    {x : Compartment H J n → ℝ} (hx : ∀ c, 0 ≤ x c) (i : H) :
    ∑ l, stageInflow p x l i ≤
      p.ν i * x (.inr (.inl (.inl i))) + ∑ l, p.γ l i * x (.inr (.inl (.inr (l, i)))) := by
  have hE := mul_nonneg (hp.incubation_nonneg i) (hx (.inr (.inl (.inl i))))
  cases n with
  | zero => simpa using hE
  | succ m =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun l => p.γ l i * _)]
    have h0 : stageInflow p x 0 i = p.ν i * x (.inr (.inl (.inl i))) := by
      simp [stageInflow]
    have hs (k : Fin m) : stageInflow p x k.succ i =
        p.γ k.castSucc i * x (.inr (.inl (.inr (k.castSucc, i)))) := by
      simp [stageInflow, Fin.castSucc]
      rfl
    have hlast := mul_nonneg (hp.progression_nonneg (Fin.last m) i)
      (hx (.inr (.inl (.inr (Fin.last m, i)))))
    rw [h0, Finset.sum_congr rfl fun k _ => hs k]
    linarith

private theorem hostTotal_vectorField_le [Fintype H] [Fintype J] {p : Params H J n}
    (hp : p.IsAdmissible) {x : Compartment H J n → ℝ} (hx : ∀ c, 0 ≤ x c) (i : H) :
    hostTotal (vectorField p x) i ≤ p.Λh i - p.μ i * hostTotal x i := by
  have hin := sum_stageInflow_le hp hx i
  have hexit : ∑ l, (p.μ i + p.γ l i) * x (.inr (.inl (.inr (l, i)))) ≤
      ∑ l, stageExit p l i * x (.inr (.inl (.inr (l, i)))) :=
    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
      (by simp only [stageExit]; linarith [hp.recovery_nonneg l i]) (hx _)
  simp only [hostTotal, vectorField, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hexit ⊢
  linarith

private theorem vectorTotal_vectorField [Fintype H] [Fintype J] (p : Params H J n)
    (x : Compartment H J n → ℝ) (j : J) :
    vectorTotal (vectorField p x) j = p.Λv j - (p.μv j + p.δv j) * vectorTotal x j := by
  simp only [vectorTotal, vectorField]
  ring

private theorem contDiff_vectorField [Fintype H] [Fintype J] (p : Params H J n) :
    ContDiff ℝ 1 (vectorField p) := by
  refine contDiff_pi.2 fun c => ?_
  rcases c with (i | j) | ((i | ⟨l, i⟩) | j)
  · simp only [vectorField, hostIncidence]
    fun_prop
  · simp only [vectorField, vectorIncidence]
    fun_prop
  · simp only [vectorField, hostIncidence]
    fun_prop
  · simp only [vectorField, stageInflow]
    split_ifs <;> fun_prop
  · simp only [vectorField, vectorIncidence]
    fun_prop

/-- **Nonnegativity is preserved.** For admissible parameters, a solution of the limiting
system (2) on `[0, ∞)` whose compartments are all nonnegative at `t = 0` has all compartments
nonnegative at every `t ≥ 0`.

Source: derived here. -/
theorem IsSolution.nonneg [Fintype H] [Fintype J] {p : Params H J n} (hp : p.IsAdmissible)
    {x : ℝ → Compartment H J n → ℝ} (hx : IsSolution p x) (h0 : ∀ c, 0 ≤ x 0 c) {t : ℝ}
    (ht : 0 ≤ t) (c : Compartment H J n) : 0 ≤ x t c := by
  have h0' : x 0 ∈ {y : Compartment H J n → ℝ | ∀ c, 0 ≤ y c} := h0
  have hmem : x t ∈ {y : Compartment H J n → ℝ | ∀ c, 0 ≤ y c} := by
    rw [orthant_eq_polyhedron] at h0' ⊢
    refine MathlibExt.Analysis.ODE.mapsTo_polyhedron (contDiff_vectorField p).locallyLipschitz
      ?_ (fun s hs => (hx s hs.1).mono Set.Icc_subset_Ici_self) h0' ⟨ht, le_rfl⟩
    intro y hy k hk
    have hy' : ∀ c, 0 ≤ y c := by
      rw [← orthant_eq_polyhedron] at hy
      exact hy
    simp only [Pi.zero_apply, neg_apply, ContinuousLinearMap.proj_apply, Left.neg_nonpos_iff,
      neg_eq_zero] at hk ⊢
    exact vectorField_nonneg_of_eq_zero hp hy' hk
  exact hmem c

/-- **`Ω` is positively invariant.** For admissible parameters, a solution of the limiting
system (2) on `[0, ∞)` that starts in `feasibleRegion p` stays in it at every `t ≥ 0`.

Source: [D. Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*
(§2, the set Ω)][bichara2018multihost]. -/
theorem IsSolution.mem_feasibleRegion [Fintype H] [Fintype J] {p : Params H J n}
    (hp : p.IsAdmissible) {x : ℝ → Compartment H J n → ℝ} (hx : IsSolution p x)
    (h0 : x 0 ∈ feasibleRegion p) {t : ℝ} (ht : 0 ≤ t) : x t ∈ feasibleRegion p := by
  rw [feasibleRegion_eq_polyhedron] at h0 ⊢
  refine MathlibExt.Analysis.ODE.mapsTo_polyhedron (contDiff_vectorField p).locallyLipschitz
    ?_ (fun s hs => (hx s hs.1).mono Set.Icc_subset_Ici_self) h0 ⟨ht, le_rfl⟩
  intro y hy k hk
  rw [← feasibleRegion_eq_polyhedron] at hy
  obtain ⟨hy0, -, -⟩ := hy
  rcases k with c | i | j
  · simp only [constraint, bound, neg_apply, ContinuousLinearMap.proj_apply,
      Left.neg_nonpos_iff, neg_eq_zero] at hk ⊢
    exact vectorField_nonneg_of_eq_zero hp hy0 hk
  · simp only [constraint, bound, hostTotalCLM_apply] at hk ⊢
    have := hostTotal_vectorField_le hp hy0 i
    rw [hk, mortality_mul_hostPopulation hp] at this
    linarith
  · simp only [constraint, bound, vectorTotalCLM_apply] at hk ⊢
    rw [vectorTotal_vectorField, hk, exit_mul_vectorPopulation hp, sub_self]

/-- **`Ω` is compact.** `feasibleRegion p` is a compact subset of the state space.

Source: [D. Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*
(§2, the set Ω)][bichara2018multihost]. -/
theorem isCompact_feasibleRegion (p : Params H J n) : IsCompact (feasibleRegion p) := by
  let cap : Compartment H J n → ℝ
    | .inl (.inl i) => hostPopulation p i
    | .inl (.inr j) => vectorPopulation p j
    | .inr (.inl (.inl i)) => hostPopulation p i
    | .inr (.inl (.inr (_, i))) => hostPopulation p i
    | .inr (.inr j) => vectorPopulation p j
  have hclosed : IsClosed (feasibleRegion p) := by
    simp only [feasibleRegion, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun c => ?_).inter
      ((isClosed_iInter fun i => ?_).inter (isClosed_iInter fun j => ?_))
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le (by simp only [hostTotal]; fun_prop) continuous_const
    · exact isClosed_le (by simp only [vectorTotal]; fun_prop) continuous_const
  refine (isCompact_univ_pi fun c => isCompact_Icc (a := 0) (b := cap c)).of_isClosed_subset
    hclosed ?_
  rintro x ⟨hx0, hxh, hxv⟩ c -
  refine ⟨hx0 c, ?_⟩
  have hI (l : Fin n) (i : H) : x (.inr (.inl (.inr (l, i)))) ≤
      ∑ l, x (.inr (.inl (.inr (l, i)))) :=
    Finset.single_le_sum (f := fun l => x (.inr (.inl (.inr (l, i))))) (fun l _ => hx0 _)
      (Finset.mem_univ l)
  have hIs (i : H) : 0 ≤ ∑ l, x (.inr (.inl (.inr (l, i)))) :=
    Finset.sum_nonneg fun l _ => hx0 _
  rcases c with (i | j) | ((i | ⟨l, i⟩) | j)
  · have := hxh i; simp only [hostTotal] at this; simp only [cap]
    linarith [hx0 (.inr (.inl (.inl i))), hIs i]
  · have := hxv j; simp only [vectorTotal] at this; simp only [cap]
    linarith [hx0 (.inr (.inr j))]
  · have := hxh i; simp only [hostTotal] at this; simp only [cap]
    linarith [hx0 (.inl (.inl i)), hIs i]
  · have := hxh i; simp only [hostTotal] at this; simp only [cap]
    linarith [hx0 (.inl (.inl i)), hx0 (.inr (.inl (.inl i))), hI l i]
  · have := hxv j; simp only [vectorTotal] at this; simp only [cap]
    linarith [hx0 (.inl (.inr j))]

/-! #### Attraction of `Ω` -/

-- The state obtained by scaling each species block by `min 1 (N / total)`; it lies in `Ω`
-- for a nonnegative state.
private noncomputable def shrink (p : Params H J n) (x : Compartment H J n → ℝ) :
    Compartment H J n → ℝ
  | .inl (.inl i) => min 1 (hostPopulation p i / hostTotal x i) * x (.inl (.inl i))
  | .inl (.inr j) => min 1 (vectorPopulation p j / vectorTotal x j) * x (.inl (.inr j))
  | .inr (.inl (.inl i)) =>
      min 1 (hostPopulation p i / hostTotal x i) * x (.inr (.inl (.inl i)))
  | .inr (.inl (.inr (l, i))) =>
      min 1 (hostPopulation p i / hostTotal x i) * x (.inr (.inl (.inr (l, i))))
  | .inr (.inr j) => min 1 (vectorPopulation p j / vectorTotal x j) * x (.inr (.inr j))

private theorem scale_nonneg {N T : ℝ} (hN : 0 < N) (hT : 0 ≤ T) : 0 ≤ min 1 (N / T) :=
  le_min zero_le_one (div_nonneg hN.le hT)

private theorem scale_mul_le {N T : ℝ} (hN : 0 < N) (hT : 0 ≤ T) : min 1 (N / T) * T ≤ N := by
  rcases hT.eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact hN.le
  · calc min 1 (N / T) * T ≤ N / T * T := mul_le_mul_of_nonneg_right (min_le_right _ _) h.le
      _ = N := div_mul_cancel₀ N h.ne'

private theorem abs_sub_scale_le {N T y : ℝ} (hN : 0 < N) (hy : 0 ≤ y) (hyT : y ≤ T) :
    |y - min 1 (N / T) * y| ≤ max 0 (T - N) := by
  rcases le_or_gt T N with hTN | hNT
  · rcases (hy.trans hyT).eq_or_lt with h | h
    · have : y = 0 := le_antisymm (h ▸ hyT) hy
      simp [this]
    · have : min 1 (N / T) = 1 := min_eq_left ((one_le_div h).2 hTN)
      simp [this]
  · have hT : 0 < T := hN.trans hNT
    have hθ : min 1 (N / T) = N / T := min_eq_right ((div_le_one hT).2 hNT.le)
    have hkey : y - N / T * y = y * (T - N) / T := by
      field_simp
    rw [hθ, hkey, abs_of_nonneg (div_nonneg (mul_nonneg hy (sub_nonneg.2 hNT.le)) hT.le),
      max_eq_right (sub_nonneg.2 hNT.le)]
    calc y * (T - N) / T ≤ T * (T - N) / T := by gcongr
      _ = T - N := by field_simp

private theorem le_hostTotal {x : Compartment H J n → ℝ} (hx : ∀ c, 0 ≤ x c) (i : H) :
    x (.inl (.inl i)) ≤ hostTotal x i ∧ x (.inr (.inl (.inl i))) ≤ hostTotal x i ∧
      ∀ l, x (.inr (.inl (.inr (l, i)))) ≤ hostTotal x i := by
  have hs : 0 ≤ ∑ l, x (.inr (.inl (.inr (l, i)))) := Finset.sum_nonneg fun l _ => hx _
  refine ⟨?_, ?_, fun l => ?_⟩
  · simp only [hostTotal]
    linarith [hx (.inr (.inl (.inl i)))]
  · simp only [hostTotal]
    linarith [hx (.inl (.inl i))]
  · have := Finset.single_le_sum (f := fun l => x (.inr (.inl (.inr (l, i))))) (fun l _ => hx _)
      (Finset.mem_univ l)
    simp only [hostTotal]
    linarith [hx (.inl (.inl i)), hx (.inr (.inl (.inl i)))]

private theorem hostTotal_nonneg {x : Compartment H J n → ℝ} (hx : ∀ c, 0 ≤ x c) (i : H) :
    0 ≤ hostTotal x i :=
  (hx _).trans (le_hostTotal hx i).1

private theorem vectorTotal_nonneg {x : Compartment H J n → ℝ} (hx : ∀ c, 0 ≤ x c) (j : J) :
    0 ≤ vectorTotal x j :=
  add_nonneg (hx _) (hx _)

private theorem shrink_mem_feasibleRegion {p : Params H J n} (hp : p.IsAdmissible)
    {x : Compartment H J n → ℝ} (hx : ∀ c, 0 ≤ x c) : shrink p x ∈ feasibleRegion p := by
  have hθ (i : H) := scale_nonneg (hostPopulation_pos hp i) (hostTotal_nonneg hx i)
  have hφ (j : J) := scale_nonneg (vectorPopulation_pos hp j) (vectorTotal_nonneg hx j)
  refine ⟨fun c => ?_, fun i => ?_, fun j => ?_⟩
  · rcases c with (i | j) | ((i | ⟨l, i⟩) | j)
    · exact mul_nonneg (hθ i) (hx _)
    · exact mul_nonneg (hφ j) (hx _)
    · exact mul_nonneg (hθ i) (hx _)
    · exact mul_nonneg (hθ i) (hx _)
    · exact mul_nonneg (hφ j) (hx _)
  · have h : hostTotal (shrink p x) i =
        min 1 (hostPopulation p i / hostTotal x i) * hostTotal x i := by
      simp only [hostTotal, shrink, ← Finset.mul_sum]
      ring
    rw [h]
    exact scale_mul_le (hostPopulation_pos hp i) (hostTotal_nonneg hx i)
  · have h : vectorTotal (shrink p x) j =
        min 1 (vectorPopulation p j / vectorTotal x j) * vectorTotal x j := by
      simp only [vectorTotal, shrink]
      ring
    rw [h]
    exact scale_mul_le (vectorPopulation_pos hp j) (vectorTotal_nonneg hx j)

private theorem dist_shrink_le [Fintype H] [Fintype J] {p : Params H J n}
    (hp : p.IsAdmissible) {x : Compartment H J n → ℝ} (hx : ∀ c, 0 ≤ x c) :
    dist x (shrink p x) ≤ ∑ i, max 0 (hostTotal x i - hostPopulation p i) +
      ∑ j, max 0 (vectorTotal x j - vectorPopulation p j) := by
  have hH : 0 ≤ ∑ i, max 0 (hostTotal x i - hostPopulation p i) :=
    Finset.sum_nonneg fun i _ => le_max_left _ _
  have hV : 0 ≤ ∑ j, max 0 (vectorTotal x j - vectorPopulation p j) :=
    Finset.sum_nonneg fun j _ => le_max_left _ _
  have hhost (i : H) : max 0 (hostTotal x i - hostPopulation p i) ≤
      ∑ i, max 0 (hostTotal x i - hostPopulation p i) +
        ∑ j, max 0 (vectorTotal x j - vectorPopulation p j) :=
    (Finset.single_le_sum (f := fun i => max 0 (hostTotal x i - hostPopulation p i))
      (fun i _ => le_max_left _ _) (Finset.mem_univ i)).trans (le_add_of_nonneg_right hV)
  have hvec (j : J) : max 0 (vectorTotal x j - vectorPopulation p j) ≤
      ∑ i, max 0 (hostTotal x i - hostPopulation p i) +
        ∑ j, max 0 (vectorTotal x j - vectorPopulation p j) :=
    (Finset.single_le_sum (f := fun j => max 0 (vectorTotal x j - vectorPopulation p j))
      (fun j _ => le_max_left _ _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left hH)
  have hSv (j : J) : x (.inl (.inr j)) ≤ vectorTotal x j := by
    simp only [vectorTotal]
    linarith [hx (.inr (.inr j))]
  have hIv (j : J) : x (.inr (.inr j)) ≤ vectorTotal x j := by
    simp only [vectorTotal]
    linarith [hx (.inl (.inr j))]
  refine (dist_pi_le_iff (add_nonneg hH hV)).2 fun c => ?_
  rw [Real.dist_eq]
  rcases c with (i | j) | ((i | ⟨l, i⟩) | j)
  · exact (abs_sub_scale_le (hostPopulation_pos hp i) (hx _) (le_hostTotal hx i).1).trans
      (hhost i)
  · exact (abs_sub_scale_le (vectorPopulation_pos hp j) (hx _) (hSv j)).trans (hvec j)
  · exact (abs_sub_scale_le (hostPopulation_pos hp i) (hx _) (le_hostTotal hx i).2.1).trans
      (hhost i)
  · exact (abs_sub_scale_le (hostPopulation_pos hp i) (hx _) ((le_hostTotal hx i).2.2 l)).trans
      (hhost i)
  · exact (abs_sub_scale_le (vectorPopulation_pos hp j) (hx _) (hIv j)).trans (hvec j)

private theorem tendsto_max_zero_of_deriv_le {f f' : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ t, 1 ≤ t → HasDerivAt f (f' t) t) (hle : ∀ t, 1 ≤ t → f' t ≤ -r * f t) :
    Filter.Tendsto (fun t => max 0 (f t)) Filter.atTop (nhds 0) := by
  have hb (t : ℝ) (ht : 1 ≤ t) : f t ≤ |f 1| * Real.exp (-r * (t - 1)) := by
    have h := MathlibExt.Analysis.ODE.ComparisonBounds.le_of_decay_from (w := f)
      (a := fun _ => r) (g := fun s => f' s + r * f s) (lam := r) (G := 0) (T := 1) hr le_rfl
      (fun s hs => (hf s hs).congr_deriv (by ring)) (fun s _ => le_rfl)
      (fun s hs => by linarith [hle s hs]) ht
    simpa using h
  have h1 : Filter.Tendsto (fun t : ℝ => r * (t - 1)) Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_add_const_right Filter.atTop (-1) Filter.tendsto_id).const_mul_atTop
      hr |>.congr fun t => by simp [sub_eq_add_neg]
  have h2 : Filter.Tendsto (fun t => |f 1| * Real.exp (-r * (t - 1))) Filter.atTop (nhds 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul |f 1|
    simpa [Function.comp_def, neg_mul] using this
  refine squeeze_zero' (Filter.Eventually.of_forall fun t => le_max_left _ _) ?_ h2
  exact Filter.eventually_atTop.2 ⟨1, fun t ht => max_le (by positivity) (hb t ht)⟩

/-- **`Ω` attracts the nonnegative states.** For admissible parameters, along every solution of
the limiting system (2) on `[0, ∞)` whose compartments are all nonnegative at `t = 0`, the
distance from `x t` to `feasibleRegion p` tends to `0` as `t → ∞`.

Source: [D. Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*
(§2, the set Ω)][bichara2018multihost]. -/
theorem IsSolution.tendsto_infDist_feasibleRegion [Fintype H] [Fintype J] {p : Params H J n}
    (hp : p.IsAdmissible) {x : ℝ → Compartment H J n → ℝ} (hx : IsSolution p x)
    (h0 : ∀ c, 0 ≤ x 0 c) :
    Filter.Tendsto (fun t => Metric.infDist (x t) (feasibleRegion p)) Filter.atTop (nhds 0) := by
  have hnn (t : ℝ) (ht : 0 ≤ t) : ∀ c, 0 ≤ x t c := fun c => hx.nonneg hp h0 ht c
  have hderiv (t : ℝ) (ht : 1 ≤ t) : HasDerivAt x (vectorField p (x t)) t :=
    (hx t (by linarith)).hasDerivAt (Ici_mem_nhds (by linarith))
  have hhost (i : H) : Filter.Tendsto (fun t => max 0 (hostTotal (x t) i - hostPopulation p i))
      Filter.atTop (nhds 0) := by
    refine tendsto_max_zero_of_deriv_le (hp.hostMortality_pos i)
      (f' := fun t => hostTotal (vectorField p (x t)) i) (fun t ht => ?_) (fun t ht => ?_)
    · have h := ((hostTotalCLM (J := J) (n := n) i).hasFDerivAt.comp_hasDerivAt t
        (hderiv t ht)).sub_const (hostPopulation p i)
      simpa only [Function.comp_def, hostTotalCLM_apply] using h
    · have h1 := hostTotal_vectorField_le hp (hnn t (by linarith)) i
      have h2 := mortality_mul_hostPopulation hp i
      linarith
  have hvec (j : J) : Filter.Tendsto
      (fun t => max 0 (vectorTotal (x t) j - vectorPopulation p j)) Filter.atTop (nhds 0) := by
    refine tendsto_max_zero_of_deriv_le (hp.vectorExit_pos j)
      (f' := fun t => vectorTotal (vectorField p (x t)) j) (fun t ht => ?_) (fun t _ => ?_)
    · have h := ((vectorTotalCLM (H := H) (n := n) j).hasFDerivAt.comp_hasDerivAt t
        (hderiv t ht)).sub_const (vectorPopulation p j)
      simpa only [Function.comp_def, vectorTotalCLM_apply] using h
    · have h2 := exit_mul_vectorPopulation hp j
      rw [vectorTotal_vectorField]
      linarith
  have hD : Filter.Tendsto (fun t => ∑ i, max 0 (hostTotal (x t) i - hostPopulation p i) +
      ∑ j, max 0 (vectorTotal (x t) j - vectorPopulation p j)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_finsetSum _ fun i _ => hhost i).add
      (tendsto_finsetSum _ fun j _ => hvec j)
  refine squeeze_zero' (Filter.Eventually.of_forall fun t => Metric.infDist_nonneg) ?_ hD
  refine Filter.eventually_atTop.2 ⟨0, fun t ht => ?_⟩
  exact (Metric.infDist_le_dist_of_mem (shrink_mem_feasibleRegion hp (hnn t ht))).trans
    (dist_shrink_le hp (hnn t ht))

end LimitingSystem

end WantedExt.Biology.MultiHostMultiStageMultiVectorWanted
