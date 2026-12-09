/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the elastic phase-field tumour control problem

* the pointwise sparsity step `eq_zero_iff_of_vi`, with boundary probes showing that `γ₂ > 0` and
  `wbar > 0` cannot be dropped;
* `IsH1` rejects a gradient witness outside `L²(Ω)`;
* the symmetrized identity tensor satisfies the symmetry and coercivity part of (A1);
* the zero control is admissible when `w₁lo ≤ 0 ≤ w₁hi`;
* non-vacuity of the solution notions: for data with `ℰ̄ = 0`, `Ψ'(0) = 0`, `λ_a k(0) = 0`,
  `B σ_c = 0`, zero traction, zero initial data and zero targets, the zero state is a weak solution
  for the zero control, the zero adjoint state is a weak solution of the adjoint system, and the
  first-order optimality system holds. This joint witness is degenerate: every state and adjoint
  variable vanishes.
-/

open MeasureTheory Set Filter
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.ElasticPhaseFieldTumourControl

variable {d : ℕ}

/-! ### Pointwise sparsity -/

/-- A vanishing control with sensitivity below the weight: `w = 0`, `λ = 1/2`, `s = 1/2 ≤ γ₄`. -/
example : (0 : ℝ) = 0 ↔ (1 / 2 : ℝ) ≤ 1 :=
  eq_zero_iff_of_vi (γ₂ := 1) (wbar := 1) (lam := 1 / 2) one_pos zero_le_one one_pos
    ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (fun h => absurd h (lt_irrefl 0))
    (fun y _ => le_of_eq (by ring))

/-- An active control: `w = 1/2`, `λ = 1`, `s = γ₂ w + γ₄ = 3/2`, so `s > γ₄`. -/
example : ¬ (3 / 2 : ℝ) ≤ 1 := by
  have h := eq_zero_iff_of_vi (γ₂ := 1) (γ₄ := 1) (wbar := 1) (w := 1 / 2) (s := 3 / 2)
    (lam := 1) one_pos zero_le_one one_pos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    (fun _ => rfl) (fun y _ => le_of_eq (by ring))
  intro hs
  have := h.2 hs
  norm_num at this

/-- The nutrient-drug form: `w = 0`, `λ = 1/2`, `s = -1/2 ≥ -γ₅`. -/
example : (0 : ℝ) = 0 ↔ -1 ≤ (-1 / 2 : ℝ) :=
  eq_zero_iff_of_vi' (γ₃ := 1) (wbar := 1) (lam := 1 / 2) one_pos zero_le_one one_pos
    ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (fun h => absurd h (lt_irrefl 0))
    (fun y _ => le_of_eq (by ring))

/-- **`γ₂ > 0` cannot be dropped.** With `γ₂ = 0`, `γ₄ = wbar = 1`, the values `w = 1/2`, `λ = 1`,
`s = 1` satisfy the pointwise variational inequality, but `w ≠ 0` while `s ≤ γ₄`. -/
example : ∃ w s lam : ℝ, w ∈ Icc (0 : ℝ) 1 ∧ lam ∈ Icc (-1 : ℝ) 1 ∧ (0 < w → lam = 1) ∧
    (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ (0 * w + 1 * lam - s) * (y - w)) ∧ ¬ (w = 0 ↔ s ≤ 1) :=
  ⟨1 / 2, 1, 1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, le_rfl⟩, fun _ => rfl,
    fun y _ => by norm_num, by norm_num⟩

/-- **`wbar > 0` cannot be dropped.** With `wbar = 0` the only value is `w = 0`, the pointwise
variational inequality holds for every `s`, and `s = 2 > γ₄ = 1`. -/
example : ∃ w s lam : ℝ, w ∈ Icc (0 : ℝ) 0 ∧ lam ∈ Icc (-1 : ℝ) 1 ∧ (0 < w → lam = 1) ∧
    (∀ y ∈ Icc (0 : ℝ) 0, 0 ≤ (1 * w + 1 * lam - s) * (y - w)) ∧ ¬ (w = 0 ↔ s ≤ 1) :=
  ⟨0, 2, 1, ⟨le_rfl, le_rfl⟩, ⟨by norm_num, le_rfl⟩, fun h => absurd h (lt_irrefl 0),
    fun y hy => by rw [show y = 0 from le_antisymm hy.2 hy.1]; norm_num, by norm_num⟩

/-! ### Weak-derivative witnesses must be square integrable -/

/-- **`IsH1` rejects a witness outside `L²(Ω)`.** On `Ω = ℝ¹` the constant gradient witness `1`
of the zero function is not square integrable (Lebesgue measure is infinite), so `IsH1` fails. -/
example : ¬ IsH1 (univ : Set (E 1)) 0 (fun _ _ => 1) := by
  rintro ⟨-, h⟩
  have h₀ : MemLp (fun _ : E 1 => (1 : ℝ)) 2 volume := by
    simpa [Measure.restrict_univ] using (h 0).1
  rw [memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top] at h₀
  rcases h₀ with h₁ | h₁
  · exact one_ne_zero h₁
  · rw [measure_univ_of_isAddLeftInvariant] at h₁
    exact lt_irrefl _ h₁

/-! ### Elasticity tensor -/

/-- **Symmetrized identity tensor.** `𝒞ᵢⱼₖₗ = (δᵢₖ δⱼₗ + δⱼₖ δᵢₗ) / 2`. -/
noncomputable def symId (d : ℕ) : Tensor4 d :=
  fun i j k l => ((if k = i ∧ l = j then 1 else 0) + (if k = j ∧ l = i then 1 else 0)) / 2

/-- **The symmetrized identity symmetrizes.** `𝒞A = (A + Aᵀ) / 2`. -/
theorem apply4_symId (A : Tensor2 d) : apply4 (symId d) A = fun i j => (A i j + A j i) / 2 := by
  funext i j
  simp only [apply4, symId, add_div, add_mul, Finset.sum_add_distrib, ite_and, div_mul_eq_mul_div,
    ite_mul, one_mul, zero_mul, ← Finset.sum_div]
  simp [Finset.sum_ite_eq']

/-- **The symmetrized identity tensor satisfies the tensor part of (A1)** with `c₀ = 1`: it has
the major and minor symmetries and `A : 𝒞A ≥ |A|²` for symmetric `A`. -/
theorem symId_hypotheses :
    (∀ i j k l, symId d i j k l = symId d k l i j ∧ symId d i j k l = symId d j i k l) ∧
    ∃ c₀ > (0 : ℝ), ∀ A : Tensor2 d, IsSymm2 A →
      c₀ * frobSq A ≤ contract A (apply4 (symId d) A) := by
  refine ⟨fun i j k l => ⟨?_, ?_⟩, 1, one_pos, fun A hA => ?_⟩
  · simp only [symId, @eq_comm _ k i, @eq_comm _ l j, @eq_comm _ k j, @eq_comm _ l i, and_comm]
  · simp only [symId]
    rw [add_comm]
  · rw [apply4_symId, one_mul]
    apply le_of_eq
    simp only [frobSq, contract]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA j i]
    ring

/-! ### Admissible controls -/

/-- **The zero control is admissible** when `w₁lo ≤ 0 ≤ w₁hi` almost everywhere on `Σ` and
`wbar ≥ 0`. -/
theorem admissible_zero (P : ControlProblem d)
    (hb : ∀ᵐ z ∂lateralMeasure P.T P.Ω, P.w₁lo z.1 z.2 ≤ 0 ∧ 0 ≤ P.w₁hi z.1 z.2)
    (hw : 0 ≤ P.wbar) : P.Admissible ⟨0, 0, 0⟩ := by
  refine ⟨?_, hb.mono fun z hz => by simpa using hz, aestronglyMeasurable_const,
    Eventually.of_forall fun _ => ⟨le_rfl, hw⟩, aestronglyMeasurable_const,
    Eventually.of_forall fun _ => ⟨le_rfl, hw⟩⟩
  exact (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ × E d => (0 : ℝ)) _)

/-! ### Zero solutions -/

/-- **The zero state**: every variable and witness is `0`. -/
def zeroState (d : ℕ) : State d := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- **The zero adjoint state**: every variable and witness is `0`. -/
def zeroAdjoint (d : ℕ) : Adjoint d := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem isWeakPartialDerivOn_zero (Ω : Set (E d)) (i : Fin d) :
    IsWeakPartialDerivOn Ω i 0 0 := by
  intro φ _
  simp

theorem isH1_zero (Ω : Set (E d)) : IsH1 Ω 0 0 :=
  ⟨MemLp.zero, fun i => ⟨MemLp.zero, isWeakPartialDerivOn_zero Ω i⟩⟩

theorem partialDeriv_zero (i : Fin d) : partialDeriv i (0 : E d → ℝ) = 0 := by
  funext x
  simp [partialDeriv]

theorem isTrace_zero (Ω : Set (E d)) : IsTrace Ω 0 0 0 :=
  ⟨MemLp.zero, fun _ => 0, fun _ => ⟨contDiff_const, HasCompactSupport.zero⟩, by simp,
    fun i => by simp [partialDeriv_zero], by simp⟩

theorem isL2H1_zero (T : ℝ) (Ω : Set (E d)) : IsL2H1 T Ω 0 0 :=
  ⟨MemLp.zero, fun _ => MemLp.zero,
    Eventually.of_forall fun _ i => isWeakPartialDerivOn_zero Ω i⟩

theorem isL2H1Trace_zero (T : ℝ) (Ω : Set (E d)) : IsL2H1Trace T Ω 0 0 0 :=
  ⟨isL2H1_zero T Ω, MemLp.zero, Eventually.of_forall fun _ => isTrace_zero Ω⟩

theorem isContL2_zero (T : ℝ) (Ω : Set (E d)) : IsContL2 T Ω 0 :=
  ⟨fun _ _ => MemLp.zero, fun _ _ => by simpa using tendsto_const_nhds⟩

theorem isL2H2N_zero (T : ℝ) (Ω : Set (E d)) : IsL2H2N T Ω 0 0 0 :=
  ⟨isL2H1_zero T Ω, fun _ => isL2H1_zero T Ω, Eventually.of_forall fun _ ψ _ _ => by simp⟩

theorem stressAt_zeroState (P : ControlProblem d) (hE : P.Ebar = 0) (t : ℝ) (x : E d) :
    P.stressAt (zeroState d) t x = 0 := by
  funext i j
  simp [ControlProblem.stressAt, ControlProblem.stress, ControlProblem.strain, zeroState, apply4,
    hE]

theorem strain_zero (t : ℝ) (x : E d) :
    ControlProblem.strain (0 : Fin d → Fin d → ℝ → E d → ℝ) t x = 0 := by
  funext i j
  simp [ControlProblem.strain]

/-- **The zero state solves the state system for degenerate data.** If `ℰ̄ = 0`, `Ψ'(0) = 0`,
`λ_a k(0) = 0`, `B σ_c = 0`, the traction vanishes and `φ₀ = σ₀ = 0`, then the zero state is a
weak solution for the zero control. -/
theorem isWeakSolution_zero (P : ControlProblem d) (hE : P.Ebar = 0) (hΨ : deriv P.Ψ 0 = 0)
    (hk : P.lamA * P.k 0 = 0) (hB : P.B * P.sigC = 0) (hg : P.traction = 0) (hφ₀ : P.φ₀ = 0)
    (hσ₀ : P.σ₀ = 0) : P.IsWeakSolution ⟨0, 0, 0⟩ (zeroState d) := by
  refine ⟨⟨isL2H2N_zero _ _, ⟨0, Eventually.of_forall fun _ => by simp [zeroState]⟩,
      isContL2_zero _ _,
      by simp [zeroState, hφ₀]⟩,
    isL2H1_zero _ _,
    ⟨isL2H1Trace_zero _ _, ⟨0, Eventually.of_forall fun _ => by simp [zeroState]⟩,
      fun _ => ⟨isContL2_zero _ _, by simp [zeroState, hσ₀]⟩⟩,
    ⟨fun i => ⟨isL2H1Trace_zero _ _, Eventually.of_forall fun _ => rfl⟩,
      3, by norm_num, 0, Eventually.of_forall fun _ i => by simp [zeroState]⟩, ?_, ?_, ?_, ?_⟩
  · intro θ _ ζ Dζ _
    simp [zeroState, ControlProblem.growth, hk]
  · intro θ _ ζ Dζ _
    simp only [stressAt_zeroState P hE]
    simp [zeroState, hΨ, contract]
  · intro θ _ ζ Dζ ζΓ _ _
    simp [zeroState, ControlProblem.nutrientSource, hB]
  · intro θ _ η Dη ηΓ _
    simp only [stressAt_zeroState P hE]
    simp [contract, hg]

/-- **The zero adjoint state solves the adjoint system for degenerate data.** Under the hypotheses
of `isWeakSolution_zero` together with `φ_Ω = 0` and `φ_Q = 0`, the zero adjoint state is a weak
solution of the adjoint system for the zero control and the zero state. -/
theorem isAdjoint_zero (P : ControlProblem d) (hE : P.Ebar = 0) (hφΩ : P.φΩ = 0)
    (hφQ : P.φQ = 0) : P.IsAdjoint ⟨0, 0, 0⟩ (zeroState d) (zeroAdjoint d) := by
  refine ⟨⟨isL2H2N_zero _ _, isContL2_zero _ _,
      Eventually.of_forall fun x => by simp [zeroAdjoint, zeroState, hφΩ]⟩,
    MemLp.zero, ⟨isL2H1Trace_zero _ _, fun _ => ⟨isContL2_zero _ _, by simp [zeroAdjoint]⟩⟩,
    fun i => ⟨isL2H1Trace_zero _ _, Eventually.of_forall fun _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro θ _ ζ Dζ D2ζ _
    simp only [stressAt_zeroState P hE]
    simp [zeroAdjoint, zeroState, ControlProblem.adjG, ControlProblem.adjF1, hφQ, strain_zero,
      frobSq, contract]
  · intro θ _ ζ Dζ _
    simp [zeroAdjoint]
  · intro θ _ ζ Dζ ζΓ _ _
    simp [zeroAdjoint, ControlProblem.adjK]
  · intro θ _ η Dη ηΓ _
    simp only [stressAt_zeroState P hE]
    simp [zeroAdjoint, ControlProblem.adjH, strain_zero, apply4, contract]

/-- **The first-order optimality system holds for the zero solutions.** If `γ₄, γ₅ ≥ 0`, the zero
control, the zero state and the zero adjoint state satisfy `FirstOrderConditions` with
`λ₂ = λ₃ = 1`; the sparsity characterizations then read `0 = 0 ↔ 0 ≤ γ₄` and
`0 = 0 ↔ -γ₅ ≤ 0`. -/
theorem firstOrderConditions_zero (P : ControlProblem d) (hγ₄ : 0 ≤ P.γ₄) (hγ₅ : 0 ≤ P.γ₅) :
    P.FirstOrderConditions ⟨0, 0, 0⟩ (zeroState d) (zeroAdjoint d) := by
  have hsub : IsSignSubgradient P.T 0 (fun _ => 1) :=
    ⟨memLp_top_const _, Eventually.of_forall fun _ => ⟨⟨by norm_num, le_rfl⟩, fun _ => rfl⟩⟩
  refine ⟨fun _ => 1, fun _ => 1, hsub, hsub, fun y hy => ?_⟩
  obtain ⟨-, -, -, h₂, -, h₃⟩ := hy
  have i₂ : 0 ≤ ∫ t in Ioo 0 P.T, P.γ₄ * y.w₂ t :=
    integral_nonneg_of_ae (h₂.mono fun t ht => mul_nonneg hγ₄ ht.1)
  have i₃ : 0 ≤ ∫ t in Ioo 0 P.T, P.γ₅ * y.w₃ t :=
    integral_nonneg_of_ae (h₃.mono fun t ht => mul_nonneg hγ₅ ht.1)
  simpa [zeroAdjoint, zeroState] using add_nonneg i₂ i₃

/-! ### A problem with degenerate data -/

/-- **Degenerate data on a given geometry.** Domain `Ω` with boundary parts `ΓD`, `ΓN` and horizon
`T`; `β = 1`, the symmetrized identity elasticity tensor, `α_Q = 1`, `wbar = 1`, and every other
constant, function, initial datum, target, weight and box bound equal to `0`. -/
noncomputable def zeroData (Ω ΓD ΓN : Set (E d)) (T : ℝ) : ControlProblem d where
  Ω := Ω
  ΓD := ΓD
  ΓN := ΓN
  T := T
  β := 1
  B := 0
  κ := 0
  χ := 0
  lamA := 0
  lamP := 0
  lamC := 0
  sigC := 0
  C := symId d
  Ebar := 0
  Estar := 0
  traction := 0
  Ψ := fun _ => 0
  f := fun _ => 0
  gStress := fun _ => 0
  h := fun _ => 0
  k := fun _ => 0
  n := fun _ _ => 0
  φ₀ := 0
  σ₀ := 0
  φQ := 0
  φΩ := 0
  αΩ := 0
  αQ := 1
  αE := 0
  γ₁ := 0
  γ₂ := 0
  γ₃ := 0
  γ₄ := 0
  γ₅ := 0
  w₁lo := 0
  w₁hi := 0
  wbar := 1

/-- **The degenerate data satisfy (A1)–(A8) and the control bounds** on any geometry that
satisfies the domain hypotheses. -/
theorem assumptions_zeroData (Ω ΓD ΓN : Set (E d)) (T : ℝ)
    (hD : (zeroData Ω ΓD ΓN T).DomainHypotheses) : (zeroData Ω ΓD ΓN T).Assumptions := by
  obtain ⟨hsym, c₀, hc₀, hcoer⟩ := symId_hypotheses (d := d)
  refine ⟨hD, fun _ => MemLp.zero, ⟨zero_le_one, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
      le_rfl⟩, fun h => absurd h one_ne_zero, fun _ _ => rfl, fun _ _ => rfl, hsym,
    ⟨c₀, hc₀, hcoer⟩, ⟨fun _ => 0, fun _ => 0, by funext r; simp [zeroData], fun _ => le_rfl,
      contDiff_const, contDiff_const, convexOn_const 0 convex_univ, fun _ => le_rfl, 0,
      fun r z => by simp [zeroData]⟩,
    ⟨contDiff_const, 0, fun r => by simp [zeroData]⟩,
    ⟨contDiff_const, 0, fun r => by simp [zeroData]⟩,
    ⟨contDiff_const, 0, fun r => by simp [zeroData]⟩, fun _ => le_rfl,
    ⟨contDiff_const, 0, fun A => by simp [zeroData]⟩, fun _ => measurable_const,
    ⟨0, Eventually.of_forall fun x => ⟨contDiff_const, fun r => by simp [zeroData]⟩⟩,
    ⟨0, isH1_zero Ω⟩, aestronglyMeasurable_const,
    ⟨0, le_rfl, Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩,
      Eventually.of_forall fun _ => by simp [zeroData]⟩,
    aestronglyMeasurable_const, aestronglyMeasurable_const,
    Eventually.of_forall fun _ => le_rfl, one_pos,
    ⟨le_rfl, zero_le_one, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    Or.inr (Or.inl one_ne_zero), fun h => absurd h (lt_irrefl 0),
    fun h => absurd h (lt_irrefl 0), MemLp.zero, MemLp.zero⟩

/-- **A joint witness for the degenerate data.** The zero control with the zero state is optimal,
the zero adjoint state solves the adjoint system, and the first-order optimality system holds.
Every state and adjoint variable vanishes. -/
theorem zeroData_isOptimal_isAdjoint (Ω ΓD ΓN : Set (E d)) (T : ℝ) :
    (zeroData Ω ΓD ΓN T).IsOptimal ⟨0, 0, 0⟩ (zeroState d) ∧
      (zeroData Ω ΓD ΓN T).IsAdjoint ⟨0, 0, 0⟩ (zeroState d) (zeroAdjoint d) ∧
      (zeroData Ω ΓD ΓN T).FirstOrderConditions ⟨0, 0, 0⟩ (zeroState d) (zeroAdjoint d) := by
  refine ⟨⟨admissible_zero _ (Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩) zero_le_one,
      isWeakSolution_zero _ rfl (by simp [zeroData]) (by simp [zeroData]) (by simp [zeroData])
        rfl rfl rfl, fun w' X' _ _ => ?_⟩,
    isAdjoint_zero _ rfl rfl rfl, firstOrderConditions_zero _ le_rfl le_rfl⟩
  have h₀ : (zeroData Ω ΓD ΓN T).cost (zeroState d) ⟨0, 0, 0⟩ = 0 := by
    simp [ControlProblem.cost, zeroData, zeroState]
  rw [h₀]
  have h₁ : 0 ≤ ∫ z, (X'.φ z.1 z.2 - 0) ^ 2 ∂cylMeasure T Ω :=
    integral_nonneg fun _ => sq_nonneg _
  simpa [ControlProblem.cost, zeroData] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) h₁

end DomainsTest.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
