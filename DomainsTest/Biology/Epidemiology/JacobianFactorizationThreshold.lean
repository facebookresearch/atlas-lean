/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.JacobianFactorizationThreshold
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Tests for the Jacobian factorization threshold: a two-compartment model with one
infected compartment, symbolic disease block `(X₀ - 3)` and Hurwitz healthy block `(-1)`.
The characteristic polynomial factors as `(X - (X₀ - 3)) * (X + 1)`; only the first
factor is selected. Above threshold at `X₀ = 4` its ratio is `4 / 3`, and the conclusions
(positive eigenvalue, instability, `R0 > 1` for every admissible decomposition, no
sub-threshold admissible decomposition) are exercised. Below threshold at `X₀ = 2` the
ratio is `2 / 3`, the explicit decomposition has `R0 = 2 / 3`, the factorization maximum
is at most one, and the ratio does not exceed one. -/

open Matrix

namespace DomainsTest.Biology.JacobianFactorizationThreshold

open WantedExt.Biology.JacobianFactorizationThresholdWanted
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- The parameter domain: nonnegative values of the single parameter. -/
private def Ω : Set (Fin 1 → ℝ) := { b | 0 ≤ b 0 }

/-- The evaluation point. -/
private def a : Fin 1 → ℝ := fun _ => 4

/-- The diagonal of the symbolic Jacobian. -/
private noncomputable def d : Fin 1 ⊕ Fin 1 → MvPolynomial (Fin 1) ℚ
  | Sum.inl _ => MvPolynomial.X 0 - MvPolynomial.C 3
  | Sum.inr _ => -1

/-- The symbolic Jacobian: diagonal with disease block `A` and healthy block `-1`. -/
private noncomputable def J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (MvPolynomial (Fin 1) ℚ) :=
  Matrix.diagonal d

/-- The symbolic disease block. -/
private noncomputable def A : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 1) ℚ) :=
  Matrix.diagonal fun _ => MvPolynomial.X 0 - MvPolynomial.C 3

/-- The off-diagonal block vanishes. -/
private def Cmat : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- The healthy block: Hurwitz scalar `-1`. -/
private def Dmat : Matrix (Fin 1) (Fin 1) ℝ := (-1 : ℝ) • 1

/-- The symbolic factors: the Descartes factor and the discarded linear factor. -/
private noncomputable def p : Fin 2 → Polynomial (MvPolynomial (Fin 1) ℚ) :=
  ![Polynomial.X - Polynomial.C (MvPolynomial.X 0 - MvPolynomial.C 3),
    Polynomial.X - Polynomial.C (-1)]

/-- The selected family: only the Descartes factor. -/
private def S : Finset (Fin 2) := {0}

/-- Parameter evaluation at the evaluation point. -/
private noncomputable def e := MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a

/-- The vector field: the evaluated Jacobian as a linear map. -/
private noncomputable def f : ((Fin 1 ⊕ Fin 1) → ℝ) → (Fin 1 ⊕ Fin 1) → ℝ :=
  ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (J.map e)))

/-- The disease-free equilibrium. -/
private def xstar : (Fin 1 ⊕ Fin 1) → ℝ := 0

/-- The infection matrix of the admissible decomposition. -/
private noncomputable def F0 : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 1) ℚ) :=
  Matrix.diagonal fun _ => MvPolynomial.X 0

/-- The transfer matrix of the admissible decomposition. -/
private noncomputable def V0 : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 1) ℚ) :=
  Matrix.diagonal fun _ => MvPolynomial.C 3

/-- The factor ratios on this instance. -/
private noncomputable def ratio : Fin 2 → ℝ :=
  fun i => positiveTerms (-((p i).coeff 0)) a / positiveTerms ((p i).coeff 0) a

private theorem hΩ : ∀ b ∈ Ω, ∀ j, 0 ≤ b j := by
  intro b hb
  simp only [Ω, Set.mem_ofPred_eq] at hb
  rw [Fin.forall_fin_one]
  exact hb

private theorem ha : a ∈ Ω := by
  norm_num [Ω, a]

private theorem hblock : J.map e = fromBlocks (A.map e) 0 Cmat Dmat := by
  ext i j
  rcases i with (i | i) <;> rcases j with (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [J, A, Cmat, Dmat, d, Matrix.map_apply]

private theorem hD : Dmat.IsHurwitz := by
  simp only [Dmat]
  exact Matrix.isHurwitz_smul_one (show (-1 : ℝ) < 0 by norm_num)

private theorem hf : f xstar = 0 := by
  simp [f, xstar]

private theorem hzero : ∀ i, xstar (Sum.inl i) = 0 := by
  simp [xstar]

private theorem hfC1 : ContDiff ℝ 1 f :=
  ContinuousLinearMap.contDiff _

private theorem hfJ : HasFDerivAt f (LinearMap.toContinuousLinearMap
    (Matrix.toLin' (J.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a)))) xstar :=
  ContinuousLinearMap.hasFDerivAt _

private theorem hfactor : J.charpoly = ∏ i, p i := by
  simp only [J, Matrix.charpoly_diagonal, Fintype.prod_sum_type, Fin.prod_univ_one,
    Fin.prod_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one, d]

private theorem hirr : ∀ i, Irreducible (p i) := by
  rw [Fin.forall_fin_two]
  constructor
  · simp only [p, Matrix.cons_val_zero]
    exact Polynomial.irreducible_X_sub_C _
  · simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact Polynomial.irreducible_X_sub_C _

private theorem hnorm : ∀ i, ∀ b ∈ Ω, 0 < (evaluateFactor (p i) b).leadingCoeff := by
  rw [Fin.forall_fin_two]
  constructor
  · intro b _
    simp only [p, Matrix.cons_val_zero, evaluateFactor, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    rw [(Polynomial.monic_X_sub_C _).leadingCoeff]
    norm_num
  · intro b _
    simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero, evaluateFactor, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    rw [(Polynomial.monic_X_sub_C _).leadingCoeff]
    norm_num

private theorem hS : S.Nonempty := by
  simp only [S]
  exact Finset.singleton_nonempty 0

/-- The factorization maximum on this instance. -/
private noncomputable def RJ := S.sup' hS ratio

/-- The selected factor has negative constant coefficient at the evaluation point. -/
private theorem const_neg_at_a : (evaluateFactor (p 0) a).coeff 0 < 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp only [p, Matrix.cons_val_zero, evaluateFactor, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, map_sub,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, a, map_ofNat]
  norm_num

/-- The first factor is a Descartes factor. -/
private theorem descartes0 : IsDescartesFactor Ω (p 0) := by
  constructor
  · intro b _
    simp only [p, Matrix.cons_val_zero, evaluateFactor, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    refine ⟨?_, ?_, ?_⟩
    · rw [Polynomial.natDegree_X_sub_C]
      norm_num
    · rw [(Polynomial.monic_X_sub_C _).leadingCoeff]
      norm_num
    · intro d hd
      by_cases hd1 : d = 1
      · subst hd1
        simp [Polynomial.coeff_X_one, Polynomial.coeff_C_of_ne_zero one_ne_zero]
      · have hd0 : d ≠ 0 := by omega
        simp [Polynomial.coeff_X, Ne.symm hd1, Polynomial.coeff_C_of_ne_zero hd0]
  · exact ⟨a, ha, const_neg_at_a⟩

/-- The first factor has no uniformly negative root. -/
private theorem notuniform0 : ¬ HasUniformlyNegativeRoot Ω (p 0) := by
  intro h
  obtain ⟨r, hr, c, hc, heq⟩ := h (fun _ => (5 : ℝ)) (by norm_num [Ω])
  have h2 := congrArg (Polynomial.eval r) heq
  simp only [p, Matrix.cons_val_zero, evaluateFactor, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, map_sub, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_X, map_ofNat, sub_self, mul_zero] at h2
  norm_num at h2
  linarith

/-- The second factor is not a Descartes factor. -/
private theorem notdescartes1 : ¬ IsDescartesFactor Ω (p 1) := by
  intro hD
  obtain ⟨-, b, -, hlt⟩ := hD
  rw [Polynomial.coeff_zero_eq_eval_zero] at hlt
  simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero, evaluateFactor, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_X, map_neg, map_one] at hlt
  norm_num at hlt

private theorem hsel : ∀ i,
    i ∈ S ↔ IsDescartesFactor Ω (p i) ∧ ¬ HasUniformlyNegativeRoot Ω (p i) := by
  rw [Fin.forall_fin_two]
  constructor
  · constructor
    · intro _
      exact ⟨descartes0, notuniform0⟩
    · intro _
      simp only [S]
      exact Finset.mem_singleton_self 0
  · constructor
    · intro h
      simp only [S, Finset.mem_singleton] at h
      exact absurd h (by decide)
    · intro hcon
      exact absurd hcon.1 notdescartes1

private theorem hparts : ∀ i ∈ S, 0 < positiveTerms ((p i).coeff 0) a := by
  intro i hi
  simp only [S, Finset.mem_singleton] at hi
  subst hi
  have hq : (p 0).coeff 0 = MvPolynomial.C 3 - MvPolynomial.X 0 := by
    simp [p, Matrix.cons_val_zero, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero]
  rw [hq]
  have hcoeff : ((MvPolynomial.C 3 - MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)).coeff 0
      = 3 := by
    simp
  refine Finset.sum_pos' (fun m _ => mul_nonneg (le_max_right _ _) ?_) ⟨0, ?_, ?_⟩
  · exact Finset.prod_nonneg fun j _ => pow_nonneg (hΩ a ha j) _
  · exact MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; norm_num)
  · rw [hcoeff]
    simp only [Finsupp.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ ((3 : ℚ) : ℝ))]
    norm_num

/-- The explicit decomposition is admissible. -/
private theorem hFV0 : IsAdmissible Ω A F0 V0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [F0, V0, A, Matrix.sub_apply]
  · intro i j m
    by_cases hij : i = j
    · subst hij
      simp only [F0, Matrix.diagonal_apply, ite_true, MvPolynomial.coeff_X]
      split <;> norm_num
    · simp [F0, hij]
  · intro b _
    have hmap : V0.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) b)
        = Matrix.diagonal (fun _ : Fin 1 => (3 : ℝ)) := by
      ext i j
      fin_cases i; fin_cases j
      simp [V0, Matrix.map_apply, map_ofNat]
    rw [hmap]
    exact Matrix.isNonsingularMMatrix_diagonal fun _ => three_pos

/-- The threshold theorem applied to this instance. -/
private theorem thr :
    let e := MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a
    let ratio : Fin 2 → ℝ := fun i =>
      positiveTerms (-((p i).coeff 0)) a / positiveTerms ((p i).coeff 0) a
    let RJ := S.sup' hS ratio
    (∀ i ∈ S, 1 < ratio i ↔ (evaluateFactor (p i) a).coeff 0 < 0) ∧
    (1 < RJ →
      (∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ ((J.map e).map (algebraMap ℝ ℂ))) ∧
      ∃ ε > 0, ∀ δ > 0, ∃ x₀ : (Fin 1 ⊕ Fin 1) → ℝ, ‖x₀ - xstar‖ < δ ∧
        ∃ T : ℝ, 0 ≤ T ∧ ∃ x : ℝ → (Fin 1 ⊕ Fin 1) → ℝ,
          x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t)) t) ∧
          ε ≤ ‖x T - xstar‖) ∧
    (1 < RJ → ∀ F V : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 1) ℚ),
      IsAdmissible Ω A F V → 1 < R0 (F.map e) (V.map e)) ∧
    ((∃ F V : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 1) ℚ),
      IsAdmissible Ω A F V ∧ R0 (F.map e) (V.map e) ≤ 1) → RJ ≤ 1) :=
  factorization_threshold (ι := Fin 1) (κ := Fin 1) (k := 1) (n := 2) (Ω := Ω) (a := a)
    (hΩ := hΩ) (ha := ha) (J := J) (A := A) (C := Cmat) (D := Dmat) (hblock := hblock)
    (hD := hD) (f := f) (xstar := xstar) (hf := hf) (hzero := hzero) (hfC1 := hfC1)
    (hfJ := hfJ) (p := p) (hfactor := hfactor) (hirreducible := hirr) (hnormalized := hnorm)
    (S := S) (hS := hS) (hselected := hsel) (hparts := hparts)

/-- The factorization maximum exceeds one on this instance. -/
private theorem RJ_gt_one : 1 < RJ := by
  have h1 := thr.1 0 (Finset.mem_singleton_self 0)
  have hratio := h1.mpr const_neg_at_a
  have hRJ : RJ = ratio 0 := Finset.sup'_singleton _
  rw [hRJ]
  exact hratio

/-- The ratio exceeds one exactly for negative constant coefficients. -/
example : 1 < ratio 0 ↔ (evaluateFactor (p 0) a).coeff 0 < 0 :=
  thr.1 0 (Finset.mem_singleton_self 0)

/-- The factorization maximum exceeds one. -/
example : 1 < RJ := RJ_gt_one

/-- The Jacobian has a positive real eigenvalue above threshold. -/
example : ∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ ((J.map e).map (algebraMap ℝ ℂ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := thr
  exact (h2 RJ_gt_one).1

/-- The equilibrium is unstable above threshold. -/
example : ∃ ε > 0, ∀ δ > 0, ∃ x₀ : (Fin 1 ⊕ Fin 1) → ℝ, ‖x₀ - xstar‖ < δ ∧
    ∃ T : ℝ, 0 ≤ T ∧ ∃ x : ℝ → (Fin 1 ⊕ Fin 1) → ℝ,
      x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t)) t) ∧ ε ≤ ‖x T - xstar‖ := by
  obtain ⟨h1, h2, h3, h4⟩ := thr
  exact (h2 RJ_gt_one).2

/-- Every admissible decomposition has `R0 > 1` above threshold. -/
example (F V : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 1) ℚ))
    (hFV : IsAdmissible Ω A F V) : 1 < R0 (F.map e) (V.map e) := by
  obtain ⟨h1, h2, h3, h4⟩ := thr
  exact h3 RJ_gt_one F V hFV

/-- The explicit decomposition has `R0 > 1`. -/
example : 1 < R0 (F0.map e) (V0.map e) := by
  obtain ⟨h1, h2, h3, h4⟩ := thr
  exact h3 RJ_gt_one F0 V0 hFV0

/-- No admissible decomposition is sub-threshold on this instance. -/
example : ¬ ∃ F V : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 1) ℚ),
    IsAdmissible Ω A F V ∧ R0 (F.map e) (V.map e) ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := thr
  intro hex
  exact absurd (h4 hex) (not_le_of_gt RJ_gt_one)

/-- The sub-threshold evaluation point. -/
private def a₂ : Fin 1 → ℝ := fun _ => 2

/-- Parameter evaluation at the sub-threshold point. -/
private noncomputable def e₂ := MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a₂

/-- The vector field at the sub-threshold point. -/
private noncomputable def f₂ : ((Fin 1 ⊕ Fin 1) → ℝ) → (Fin 1 ⊕ Fin 1) → ℝ :=
  ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (J.map e₂)))

/-- The factor ratios at the sub-threshold point. -/
private noncomputable def ratio₂ : Fin 2 → ℝ :=
  fun i => positiveTerms (-((p i).coeff 0)) a₂ / positiveTerms ((p i).coeff 0) a₂

/-- The factorization maximum at the sub-threshold point. -/
private noncomputable def RJ₂ := S.sup' hS ratio₂

private theorem ha₂ : a₂ ∈ Ω := by
  norm_num [Ω, a₂]

private theorem hblock₂ : J.map e₂ = fromBlocks (A.map e₂) 0 Cmat Dmat := by
  ext i j
  rcases i with (i | i) <;> rcases j with (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [J, A, Cmat, Dmat, d, Matrix.map_apply]

private theorem hf₂ : f₂ xstar = 0 := by
  simp [f₂, xstar]

private theorem hfC1₂ : ContDiff ℝ 1 f₂ :=
  ContinuousLinearMap.contDiff _

private theorem hfJ₂ : HasFDerivAt f₂ (LinearMap.toContinuousLinearMap
    (Matrix.toLin' (J.map (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a₂)))) xstar :=
  ContinuousLinearMap.hasFDerivAt _

private theorem hparts₂ : ∀ i ∈ S, 0 < positiveTerms ((p i).coeff 0) a₂ := by
  intro i hi
  simp only [S, Finset.mem_singleton] at hi
  subst hi
  have hq : (p 0).coeff 0 = MvPolynomial.C 3 - MvPolynomial.X 0 := by
    simp [p, Matrix.cons_val_zero, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero]
  rw [hq]
  have hcoeff : ((MvPolynomial.C 3 - MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)).coeff 0
      = 3 := by
    simp
  refine Finset.sum_pos' (fun m _ => mul_nonneg (le_max_right _ _) ?_) ⟨0, ?_, ?_⟩
  · exact Finset.prod_nonneg fun j _ => pow_nonneg (hΩ a₂ ha₂ j) _
  · exact MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; norm_num)
  · rw [hcoeff]
    simp only [Finsupp.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ ((3 : ℚ) : ℝ))]
    norm_num

/-- The selected factor has nonnegative constant coefficient at the sub-threshold point. -/
private theorem const_nonneg_at_a₂ : 0 ≤ (evaluateFactor (p 0) a₂).coeff 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp only [p, Matrix.cons_val_zero, evaluateFactor, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, map_sub,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, a₂, map_ofNat]
  norm_num

/-- The infection matrix evaluates to `2 • 1` at the sub-threshold point. -/
private theorem F0e₂ : F0.map e₂ = (2 : ℝ) • 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [F0, e₂, a₂, Matrix.map_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
    Matrix.smul_apply, smul_eq_mul]

/-- The transfer matrix evaluates to `3 • 1` at the sub-threshold point. -/
private theorem V0e₂ : V0.map e₂ = (3 : ℝ) • 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [V0, e₂, Matrix.map_apply, map_ofNat, Matrix.smul_apply, smul_eq_mul]

/-- The explicit decomposition has `R0 = 2 / 3` at the sub-threshold point. -/
private theorem hR0₂ : R0 (F0.map e₂) (V0.map e₂) = 2 / 3 := by
  rw [F0e₂, V0e₂, R0_smul_one_of_nonneg (β := 2) (γ := 3) (by norm_num) (by norm_num)]

private theorem hR0le₂ : R0 (F0.map e₂) (V0.map e₂) ≤ 1 := by
  rw [hR0₂]
  norm_num

/-- The threshold theorem applied at the sub-threshold point. -/
private theorem thr₂ :
    let e := MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a₂
    let ratio : Fin 2 → ℝ := fun i =>
      positiveTerms (-((p i).coeff 0)) a₂ / positiveTerms ((p i).coeff 0) a₂
    let RJ := S.sup' hS ratio
    (∀ i ∈ S, 1 < ratio i ↔ (evaluateFactor (p i) a₂).coeff 0 < 0) ∧
    (1 < RJ →
      (∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ ((J.map e).map (algebraMap ℝ ℂ))) ∧
      ∃ ε > 0, ∀ δ > 0, ∃ x₀ : (Fin 1 ⊕ Fin 1) → ℝ, ‖x₀ - xstar‖ < δ ∧
        ∃ T : ℝ, 0 ≤ T ∧ ∃ x : ℝ → (Fin 1 ⊕ Fin 1) → ℝ,
          x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (f₂ (x t)) t) ∧
          ε ≤ ‖x T - xstar‖) ∧
    (1 < RJ → ∀ F V : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 1) ℚ),
      IsAdmissible Ω A F V → 1 < R0 (F.map e) (V.map e)) ∧
    ((∃ F V : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 1) ℚ),
      IsAdmissible Ω A F V ∧ R0 (F.map e) (V.map e) ≤ 1) → RJ ≤ 1) :=
  factorization_threshold (ι := Fin 1) (κ := Fin 1) (k := 1) (n := 2) (Ω := Ω) (a := a₂)
    (hΩ := hΩ) (ha := ha₂) (J := J) (A := A) (C := Cmat) (D := Dmat) (hblock := hblock₂)
    (hD := hD) (f := f₂) (xstar := xstar) (hf := hf₂) (hzero := hzero) (hfC1 := hfC1₂)
    (hfJ := hfJ₂) (p := p) (hfactor := hfactor) (hirreducible := hirr) (hnormalized := hnorm)
    (S := S) (hS := hS) (hselected := hsel) (hparts := hparts₂)

/-- The factorization maximum is at most one at the sub-threshold point. -/
private theorem RJ₂_le_one : RJ₂ ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := thr₂
  exact h4 ⟨F0, V0, hFV0, hR0le₂⟩

/-- The explicit decomposition has `R0 = 2 / 3` below threshold. -/
example : R0 (F0.map e₂) (V0.map e₂) = 2 / 3 := hR0₂

/-- The factorization maximum is at most one below threshold. -/
example : RJ₂ ≤ 1 := RJ₂_le_one

/-- The ratio does not exceed one when the constant coefficient is nonnegative. -/
example : ¬ 1 < ratio₂ 0 := by
  intro h
  have hneg := (thr₂.1 0 (Finset.mem_singleton_self 0)).mp h
  exact absurd hneg (not_lt_of_ge const_nonneg_at_a₂)

end DomainsTest.Biology.JacobianFactorizationThreshold
