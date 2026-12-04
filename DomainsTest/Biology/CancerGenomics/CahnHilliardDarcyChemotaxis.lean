/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests for the Cahn–Hilliard–Darcy tumour model with chemotaxis

* The unit ball of `ℝ³` is a bounded domain with `C³` boundary (`IsBoundedC3Domain`).
* Concrete coefficients (`m = n = 1`, `Ψ(t) = t²`, `Λ = Θ = 0`, `A = B = D = 1`) satisfy
  Assumption 2.1 (A1), (A2), (A3), (A5) for `χ = 1/2`, and zero data satisfy (A4), (A6) on any
  domain and horizon.
* With these data the zero state is a `RegularWeakSolution` for every choice of parameters and
  exponents, with estimate quantity `0`. This joint witness of all the equations is the trivial
  solution; it shows that the hypotheses of the existence and limit theorems can hold together,
  not that a nonzero solution exists.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff ENNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis

/-! ### The unit ball has `C³` boundary -/

theorem norm_sq_sub_inner_sq {x y : E 3} (hx : ‖x‖ = 1) :
    ‖y‖ ^ 2 - ⟪y, x⟫ ^ 2 = ‖y - x‖ ^ 2 - ⟪y - x, x⟫ ^ 2 := by
  rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hx]
  ring

theorem inner_sq_le_norm_sq (z x : E 3) (hx : ‖x‖ = 1) : ⟪z, x⟫ ^ 2 ≤ ‖z‖ ^ 2 := by
  have h := abs_real_inner_le_norm z x
  rw [hx, mul_one] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The unit ball of `ℝ³` has `C³` boundary: near a boundary point `x` it lies below the graph
of `y ↦ √(1 - ‖y‖² + ⟪y, x⟫²)` over `x^⊥`. -/
theorem hasBoundaryOfClass_ball : HasBoundaryOfClass 3 (ball (0 : E 3) 1) := by
  refine ⟨isOpen_ball, fun x hx => ?_⟩
  rw [frontier_ball (0 : E 3) one_ne_zero, mem_sphere_zero_iff_norm] at hx
  set g : E 3 → ℝ := fun y => Real.sqrt (1 - ‖y‖ ^ 2 + ⟪y, x⟫ ^ 2) with hg
  -- on `B(x, 1/2)` the radicand is at least `3/4`
  have hpos : ∀ y ∈ ball x (1 / 2), 3 / 4 < 1 - ‖y‖ ^ 2 + ⟪y, x⟫ ^ 2 := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    have h1 := norm_sq_sub_inner_sq (y := y) hx
    have h2 := inner_sq_le_norm_sq (y - x) x hx
    have h3 : ‖y - x‖ ^ 2 < (1 / 2) ^ 2 := pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
    nlinarith
  have hinner : ∀ y ∈ ball x (1 / 2), 0 < ⟪y, x⟫ := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    have h := real_inner_le_norm (x - y) x
    rw [hx, mul_one, norm_sub_rev] at h
    have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
    rw [inner_sub_left, hxx] at h
    linarith
  refine ⟨1 / 2, by norm_num, x, hx, g, ?_, ?_, ?_⟩
  · intro y hy
    have hne : 1 - ‖y‖ ^ 2 + ⟪y, x⟫ ^ 2 ≠ 0 := (lt_trans (by norm_num) (hpos y hy)).ne'
    have hsmooth : ContDiff ℝ 3 fun y : E 3 => 1 - ‖y‖ ^ 2 + ⟪y, x⟫ ^ 2 := by
      have h1 : ContDiff ℝ 3 fun y : E 3 => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
      have h2 : ContDiff ℝ 3 fun y : E 3 => ⟪y, x⟫ :=
        contDiff_id.inner ℝ contDiff_const
      exact (contDiff_const.sub h1).add (h2.pow 2)
    exact (hsmooth.contDiffAt.sqrt hne).contDiffWithinAt
  · intro y s
    simp only [hg]
    congr 1
    rw [norm_add_sq_real, inner_add_left, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hx, norm_smul, hx, Real.norm_eq_abs, RCLike.conj_to_real]
    have hs : |s| ^ 2 = s ^ 2 := sq_abs s
    simp only [mul_one, one_pow, hs]
    ring
  · ext y
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hy1, hy2⟩
      refine ⟨hy2, ?_⟩
      have hy1' : ‖y‖ < 1 := mem_ball_zero_iff.mp hy1
      rw [hg, Real.lt_sqrt (hinner y hy2).le]
      have : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
      linarith
    · rintro ⟨hy2, hy⟩
      refine ⟨?_, hy2⟩
      rw [hg, Real.lt_sqrt (hinner y hy2).le] at hy
      rw [mem_ball_zero_iff]
      have : ‖y‖ ^ 2 < 1 := by linarith
      nlinarith [norm_nonneg y]

/-- The unit ball of `ℝ³` is a bounded domain with `C³` boundary. -/
theorem isBoundedC3Domain_ball : IsBoundedC3Domain (ball (0 : E 3) 1) :=
  ⟨(convex_ball (0 : E 3) 1).isConnected (nonempty_ball.2 one_pos), isBounded_ball,
    hasBoundaryOfClass_ball⟩

/-! ### Coefficients and data satisfying Assumption 2.1 -/

/-- Coefficients `A = B = D = 1`, `m = n = 1`, `Ψ(t) = t²`, `Λ_φ = Θ_φ = Λ_S = Θ_S = 0`, and zero
source, boundary supply and initial data. -/
noncomputable def exampleModel (d : ℕ) : Model d where
  A := 1
  B := 1
  D := 1
  m := fun _ => 1
  n := fun _ => 1
  Ψ := fun t => t ^ 2
  Λφ := fun _ _ => 0
  Θφ := fun _ _ => 0
  ΛS := fun _ _ => 0
  ΘS := fun _ _ => 0
  Γv := fun _ _ => 0
  σInfty := fun _ _ => 0
  φ₀ := fun _ => 0
  σ₀ := fun _ => 0

theorem deriv_sq : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
  funext t
  simp

theorem deriv_deriv_sq : deriv (deriv fun t : ℝ => t ^ 2) = fun _ => 2 := by
  rw [deriv_sq]
  funext t
  simp

theorem coefficientAssumptions_exampleModel (d : ℕ) :
    CoefficientAssumptions (exampleModel d) (1 / 2) := by
  refine ⟨one_pos, one_pos, one_pos, by norm_num, continuous_const, continuous_const,
    ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, fun _ => by simp [exampleModel]⟩,
    continuous_const, continuous_const, continuous_const, continuous_const, ?_,
    fun t => sq_nonneg t, 1, 1, 1, one_pos, one_pos, one_pos, ?_, ?_, ?_, Or.inl ?_⟩
  · exact contDiff_id.pow 2
  · intro φ σ
    simp only [exampleModel, abs_zero]
    exact ⟨le_rfl, zero_le_one, zero_le_one, by positivity, by positivity⟩
  · intro t
    simp [exampleModel]
  · simp [exampleModel]
    norm_num
  · refine ⟨1, 2, one_pos, two_pos, fun t => ⟨?_, ?_, ?_⟩⟩
    · simp [exampleModel]
    · simp only [exampleModel, deriv_sq, abs_mul, abs_two]
      nlinarith [abs_nonneg t]
    · simp [exampleModel, deriv_deriv_sq]

/-- (A5) is monotone in `χ`: the example coefficients also satisfy the assumptions at
`χ = 1/4`. -/
theorem coefficientAssumptions_exampleModel_quarter (d : ℕ) :
    CoefficientAssumptions (exampleModel d) (1 / 4) :=
  (coefficientAssumptions_exampleModel d).mono (by norm_num) (by norm_num)

/-- The example coefficients violate (2.8) at `χ = 1`: `2 χ² / (D R₁) < A` fails for every
admissible `R₁ ≤ 1`, and `Ψ(t) = t² ≥ R₁ t² - R₂` for all `t` forces `R₁ ≤ 1`. -/
theorem not_coefficientAssumptions_exampleModel_one (d : ℕ) :
    ¬ CoefficientAssumptions (exampleModel d) 1 := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, R₀, R₁, R₂, -, hR₁, hR₂, -, hlow, hA, -⟩
  simp only [exampleModel] at hlow hA
  -- `R₁ ≤ 1`: evaluate the lower bound at a large `t`
  have hR₁le : R₁ ≤ 1 := by
    by_contra h
    push Not at h
    have ht := hlow (Real.sqrt (R₂ / (R₁ - 1)) + 1)
    have hpos : 0 < R₁ - 1 := by linarith
    set u := Real.sqrt (R₂ / (R₁ - 1)) with hu
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have husq : u ^ 2 = R₂ / (R₁ - 1) := Real.sq_sqrt (div_nonneg hR₂.le hpos.le)
    have : R₂ ≤ (R₁ - 1) * u ^ 2 := by rw [husq]; field_simp; rfl
    nlinarith
  have : 2 * 1 ^ 2 / (1 * R₁) ≥ 2 := by
    rw [one_pow, one_mul, mul_one, ge_iff_le, le_div_iff₀ hR₁]
    linarith
  linarith

theorem dataAssumptions_exampleModel {d : ℕ} (Ω : Set (E d)) (T : ℝ) :
    DataAssumptions (exampleModel d) Ω T := by
  refine ⟨aestronglyMeasurable_const,
    Eventually.of_forall fun t => ⟨MemLp.zero, by simp [exampleModel]⟩,
    ?_, measurable_const, ?_, MemLp.zero, fun _ _ => 0, MemLp.zero, fun α _ => ⟨MemLp.zero, ?_⟩⟩
  · simp [exampleModel]
  · simp [exampleModel]
  · refine ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun ψ _ => ?_⟩
    simp [exampleModel]

/-! ### The zero solution -/

theorem sobolevNorm_zero {d k : ℕ} {p : ℝ≥0∞} {Ω : Set (E d)} :
    (sobolevNorm k p Ω fun _ => (fun _ => 0 : E d → ℝ)) = 0 := by
  simp [sobolevNorm]

theorem isWeakDerivOn_zero {d : ℕ} {Ω : Set (E d)} {α : Fin d → ℕ} :
    IsWeakDerivOn Ω α (fun _ => 0) (fun _ => 0) :=
  ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun ψ _ => by simp⟩

theorem isSobolevWitness_zero {d k : ℕ} {p : ℝ≥0∞} {Ω : Set (E d)} :
    IsSobolevWitness k p Ω (fun _ => 0) fun _ _ => 0 :=
  ⟨MemLp.zero, fun _ _ => ⟨MemLp.zero, isWeakDerivOn_zero⟩⟩

theorem isBochnerSobolev_zero {d k : ℕ} {p s : ℝ≥0∞} {Ω : Set (E d)} {T : ℝ} :
    IsBochnerSobolev k p s Ω T (fun _ _ => 0) fun _ _ _ => 0 := by
  refine ⟨aestronglyMeasurable_const, fun _ _ => aestronglyMeasurable_const,
    Eventually.of_forall fun _ => isSobolevWitness_zero, ?_⟩
  simp [sobolevNorm_zero]

theorem dualNorm_zero {d : ℕ} {ℓ : ℝ≥0∞} {Ω : Set (E d)} :
    dualNorm ℓ Ω (fun _ _ => 0) = 0 := by
  simp [dualNorm]

theorem isWeakTimeDerivDual_zero {d : ℕ} {ℓ s : ℝ≥0∞} {Ω : Set (E d)} {T : ℝ} :
    IsWeakTimeDerivDual ℓ s Ω T (fun _ _ => 0) (fun _ => 0) fun _ _ => 0 := by
  refine ⟨MemLp.zero, aestronglyMeasurable_const, Eventually.of_forall fun _ => MemLp.zero, ?_,
    fun _ _ _ => aestronglyMeasurable_const, ?_, fun _ _ _ θ _ _ _ => ?_⟩
  · simp
  · simp [dualNorm_zero]
  · simp

theorem isTraceOn_zero {d : ℕ} {p : ℝ≥0∞} {Ω : Set (E d)} :
    IsTraceOn p Ω (fun _ => 0) (fun _ _ => 0) fun _ => 0 := by
  refine ⟨MemLp.zero, fun _ _ => 0, fun _ => ⟨contDiff_const, HasCompactSupport.zero⟩, ?_,
    fun i => ?_, ?_⟩
  · simp
  · have : partialDeriv i (fun _ : E d => (0 : ℝ)) = fun _ => 0 := by
      funext x
      simp [partialDeriv]
    simp [this]
  · simp

/-- With the example data, the zero state `φ = μ = σ = p = 0`, `v = 0` is a weak solution with
the regularity (2.13), for every permeability, chemotaxis coefficient, boundary constant, domain,
horizon and exponents. -/
noncomputable def zeroSolution {d : ℕ} (K χ b : ℝ) (Ω : Set (E d)) (T : ℝ)
    (sφ ℓ sσ kp q : ℝ≥0∞) :
    RegularWeakSolution (exampleModel d) K χ b Ω T sφ ℓ sσ kp q (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) (fun _ _ => 0) fun _ _ _ => 0 where
  Dφ := fun _ _ _ => 0
  Dμ := fun _ _ _ => 0
  Dσ := fun _ _ _ => 0
  Dp := fun _ _ _ => 0
  trσ := fun _ _ => 0
  φt := fun _ _ => 0
  σt := fun _ _ => 0
  φ_linfty_h1 := isBochnerSobolev_zero
  φ_l2_h3 := isBochnerSobolev_zero
  φ_time := isWeakTimeDerivDual_zero
  σ_linfty_l2 := isBochnerSobolev_zero
  σ_l2_h1 := isBochnerSobolev_zero
  σ_time := isWeakTimeDerivDual_zero
  trσ_measurable := measurable_const
  σ_trace := Eventually.of_forall fun _ => isTraceOn_zero
  μ_l2_h1 := isBochnerSobolev_zero
  p_h1 := isBochnerSobolev_zero
  p_mean := Eventually.of_forall fun _ => by simp
  v_l2 := fun _ => ⟨aestronglyMeasurable_const, by simp⟩
  eq_φ := Eventually.of_forall fun _ _ _ _ => by simp [exampleModel, Model.Γφ]
  eq_μ := Eventually.of_forall fun _ _ _ _ => by simp [exampleModel]
  eq_σ := Eventually.of_forall fun _ _ _ _ _ _ => by simp [exampleModel, Model.S]
  eq_p := Eventually.of_forall fun _ _ _ _ => by simp [exampleModel]
  eq_v := Eventually.of_forall fun _ _ _ => by simp
  Dv := fun _ _ _ _ => 0
  p_h2 := isBochnerSobolev_zero
  v_h1 := fun _ => isBochnerSobolev_zero

/-- The estimate quantity (2.14) of the zero solution is `0`. -/
theorem normSum_zeroSolution {d : ℕ} (K χ b : ℝ) (Ω : Set (E d)) (T : ℝ)
    (sφ ℓ sσ kp q : ℝ≥0∞) : (zeroSolution K χ b Ω T sφ ℓ sσ kp q).normSum = 0 := by
  simp [RegularWeakSolution.normSum, zeroSolution, bochnerSobolevNorm, sobolevNorm_zero,
    dualNorm_zero]

/-- The hypotheses of the three-dimensional existence theorem hold together: the unit ball, the
example data at `χ = 1/2`, and a weak solution in the sense of Definition 2.1 with the regularity
(2.13) and estimate quantity `0` for `K = b = 1`. -/
theorem threeDimensional_hypotheses_nonvacuous :
    IsBoundedC3Domain (ball (0 : E 3) 1) ∧ DataAssumptions (exampleModel 3) (ball 0 1) 1 ∧
      CoefficientAssumptions (exampleModel 3) (1 / 2) ∧
      ∃ (φ μ σ p : ℝ → E 3 → ℝ) (v : Fin 3 → ℝ → E 3 → ℝ)
        (S : RegularWeakSolution (exampleModel 3) 1 (1 / 2) 1 (ball 0 1) 1 (8 / 5) 5 (5 / 4)
          (8 / 5) (8 / 7) φ μ σ p v), S.normSum = 0 :=
  ⟨isBoundedC3Domain_ball, dataAssumptions_exampleModel _ _,
    coefficientAssumptions_exampleModel 3, _, _, _, _, _, zeroSolution _ _ _ _ _ _ _ _ _ _,
    normSum_zeroSolution _ _ _ _ _ _ _ _ _ _⟩

end DomainsTest.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
