/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import MathlibExt.Analysis.InnerProductSpace.CourantFischer
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Randomized Kaczmarz with sampling proportional to squared row norms

`randomized_kaczmarz_converges_in_expectation` gives the mean-square error estimate,
its condition-number comparison, the one-column endpoint, and sharp examples.

The proof first computes the expected decrease in squared error for one row from the
orthogonal projection identity. The least singular value bounds that decrease below.
Iterating the resulting estimate gives a finite weighted sum over row histories; the
product law of any independent sequence with these marginals identifies that sum with
the integral. The sharp examples use a padded diagonal matrix and a unit starting error.
-/

@[expose] public section

open Matrix Module Submodule Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ComplexOrder

namespace Matrix.RandomizedKaczmarz

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

local notation:max "V " n:arg => EuclideanSpace 𝕜 (Fin n)

private noncomputable abbrev rowNormal (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) : V n :=
  WithLp.toLp 2 (star (A i))

private noncomputable abbrev rowEnergy (A : Matrix (Fin m) (Fin n) 𝕜) := ∑ i, ‖rowNormal A i‖ ^ 2

private noncomputable abbrev weight (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) : ℝ :=
  ‖rowNormal A i‖ ^ 2 / rowEnergy A

private noncomputable def step (A : Matrix (Fin m) (Fin n) 𝕜) (b : V m) (i : Fin m)
    (y : V n) : V n :=
  y + ((b i - A.toEuclideanLin y i) / (‖rowNormal A i‖ ^ 2 : ℝ)) • rowNormal A i

/-- Finite expectation over a fresh independent row draw at each of the next $k$ steps,
starting at $y$, with $x$ the solution against which the squared error is measured. -/
private noncomputable def expectedError (A : Matrix (Fin m) (Fin n) 𝕜) (x : V n) : ℕ → V n → ℝ
  | 0, y => ‖y - x‖ ^ 2
  | k + 1, y => ∑ i, weight A i * expectedError A x k (step A (A.toEuclideanLin x) i y)

private theorem inner_row (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) (y : V n) :
    inner 𝕜 (rowNormal A i) y = A.toEuclideanLin y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change y.ofLp ⬝ᵥ star (star (A i)) = A i ⬝ᵥ y.ofLp
  rw [star_star, dotProduct_comm]

private theorem step_error (A : Matrix (Fin m) (Fin n) 𝕜) (x y : V n) (i : Fin m) :
    step A (A.toEuclideanLin x) i y - x =
      (𝕜 ∙ rowNormal A i)ᗮ.starProjection (y - x) := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton]
  simp only [step, inner_sub_right, inner_row, sub_div]
  rw [← neg_sub (A.toEuclideanLin y i / _) (A.toEuclideanLin x i / _), neg_smul]
  abel

private theorem weighted_drop (A : Matrix (Fin m) (Fin n) 𝕜) (x y : V n) (i : Fin m) :
    ‖rowNormal A i‖ ^ 2 * ‖step A (A.toEuclideanLin x) i y - x‖ ^ 2 =
      ‖rowNormal A i‖ ^ 2 * ‖y - x‖ ^ 2 - ‖A.toEuclideanLin (y - x) i‖ ^ 2 := by
  let a := rowNormal A i
  let z := y - x
  have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection z (𝕜 ∙ a)
  rw [step_error]
  change ‖a‖ ^ 2 * ‖(𝕜 ∙ a)ᗮ.starProjection z‖ ^ 2 = _
  have hp : ‖a‖ ^ 2 * ‖(𝕜 ∙ a).starProjection z‖ ^ 2 = ‖inner 𝕜 a z‖ ^ 2 := by
    rw [Submodule.starProjection_singleton, norm_smul, norm_div, RCLike.norm_ofReal,
      abs_of_nonneg (sq_nonneg _)]
    by_cases ha : a = 0
    · simp [ha]
    · field_simp [norm_ne_zero_iff.mpr ha]
  rw [← inner_row]
  change _ = ‖a‖ ^ 2 * ‖z‖ ^ 2 - ‖inner 𝕜 a z‖ ^ 2
  linear_combination ‖a‖ ^ 2 * hpy.symm - hp

private theorem ray_gram {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] (T : E →ₗ[𝕜] F) (z : E) :
    MathlibExt.Analysis.InnerProductSpace.CourantFischer.rayleighForm (T.adjoint ∘ₗ T) z =
      ‖T z‖ ^ 2 := by
  change RCLike.re (inner 𝕜 (T.adjoint (T z)) z) = _
  rw [LinearMap.adjoint_inner_left, ← norm_sq_eq_re_inner]

private theorem least_bound (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (z : V (n + 1)) :
    (A.toEuclideanLin.singularValues n) ^ 2 * ‖z‖ ^ 2 ≤ ‖A.toEuclideanLin z‖ ^ 2 := by
  let T := A.toEuclideanLin
  let h := T.isSymmetric_adjoint_comp_self
  have hd : finrank 𝕜 (V (n + 1)) = n + 1 := by simp
  let b := h.eigenvectorBasis hd
  rw [← ray_gram, MathlibExt.Analysis.InnerProductSpace.CourantFischer.rayleighForm_eq_expansion
    h hd, ← b.sum_sq_norm_inner_right z, Finset.mul_sum]
  apply Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (T.sq_singularValues_fin hd (Fin.last n)).le.trans
    (h.eigenvalues_antitone hd (Fin.le_last j))

private theorem least_attained (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) :
    ∃ z : V (n + 1), ‖z‖ = 1 ∧ ‖A.toEuclideanLin z‖ = A.toEuclideanLin.singularValues n := by
  let T := A.toEuclideanLin
  let h := T.isSymmetric_adjoint_comp_self
  have hd : finrank 𝕜 (V (n + 1)) = n + 1 := by simp
  let j := Fin.last n
  let b := h.eigenvectorBasis hd
  refine ⟨b j, b.orthonormal.1 j, (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg _)).mp ?_⟩
  rw [← ray_gram, MathlibExt.Analysis.InnerProductSpace.CourantFischer.rayleighForm,
    h.apply_eigenvectorBasis hd j, inner_smul_left, inner_self_eq_norm_sq_to_K,
    b.orthonormal.1 j]
  simpa [h, j] using (T.sq_singularValues_fin hd j).symm

private theorem injective_of_col (A : Matrix (Fin m) (Fin n) 𝕜) (h : LinearIndependent 𝕜 A.col) :
    Function.Injective A.toEuclideanLin :=
  (WithLp.toLp_injective 2).comp
    ((Matrix.mulVec_injective_iff.mpr h).comp (WithLp.ofLp_injective 2))

private theorem column_energy (A : Matrix (Fin m) (Fin n) 𝕜) : rowEnergy A =
    ∑ j, ‖A.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 := by
  simp only [rowEnergy, EuclideanSpace.norm_sq_eq, rowNormal, Pi.star_apply,
    RCLike.norm_conj, RCLike.star_def]
  rw [Finset.sum_comm]
  congr 1
  funext j
  congr 1
  funext i
  change ‖A i j‖ ^ 2 = ‖(A *ᵥ Pi.single j 1) i‖ ^ 2
  simp [Matrix.mulVec_single, Matrix.col]

private theorem energy_bounds (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) :
    (n + 1 : ℝ) * (A.toEuclideanLin.singularValues n) ^ 2 ≤ rowEnergy A ∧
      rowEnergy A ≤ (n + 1 : ℝ) * ‖A.toEuclideanLin.toContinuousLinearMap‖^2 := by
  rw [column_energy]
  constructor
  · calc _ = ∑ _ : Fin (n + 1), A.toEuclideanLin.singularValues n ^ 2 := by simp
         _ ≤ _ := Finset.sum_le_sum fun j _ => by
           simpa using least_bound A (EuclideanSpace.single j 1)
  · calc _ ≤ ∑ _ : Fin (n + 1), ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 :=
           Finset.sum_le_sum fun j _ => by
             apply pow_le_pow_left₀ (norm_nonneg _)
             simpa using
               A.toEuclideanLin.toContinuousLinearMap.le_opNorm (EuclideanSpace.single j 1)
         _ = _ := by simp

private theorem sum_step (A : Matrix (Fin m) (Fin n) 𝕜) (hF : 0 < rowEnergy A) (x y : V n) :
    ∑ i, weight A i * ‖step A (A.toEuclideanLin x) i y - x‖ ^ 2 =
      ‖y - x‖ ^ 2 - ‖A.toEuclideanLin (y - x)‖ ^ 2 / rowEnergy A := by
  simp only [weight, div_mul_eq_mul_div, weighted_drop, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq]
  change (rowEnergy A * _ - _) / rowEnergy A = _
  field_simp

private theorem geometric (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (hF : 0 < rowEnergy A)
    (x : V (n + 1)) (q : ℝ) (hq : 0 ≤ q)
    (hq' : q = 1 - (A.toEuclideanLin.singularValues n) ^ 2 / rowEnergy A) :
    ∀ k y, expectedError A x k y ≤ q ^ k * ‖y - x‖ ^ 2 := by
  intro k
  induction k with
  | zero => simp [expectedError]
  | succ k ih =>
    intro y
    calc expectedError A x (k + 1) y ≤
        ∑ i, q ^ k * (weight A i * ‖step A (A.toEuclideanLin x) i y - x‖ ^ 2) := by
          unfold expectedError
          apply Finset.sum_le_sum fun i _ => ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (ih _) (div_nonneg (sq_nonneg _) hF.le)
      _ = q ^ k * (‖y - x‖ ^ 2 - ‖A.toEuclideanLin (y - x)‖ ^ 2 / rowEnergy A) := by
        rw [← Finset.mul_sum, sum_step A hF]
      _ ≤ q ^ (k + 1) * ‖y - x‖ ^ 2 := by
        rw [pow_succ q k, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
        rw [hq', sub_mul, one_mul, div_mul_eq_mul_div]
        exact sub_le_sub_left (div_le_div_of_nonneg_right (least_bound A _) hF.le) _

-- The scaled condition number uses the actual least singular value (indexed from zero).
private noncomputable abbrev scaledCondition (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) : ℝ :=
  √(rowEnergy A) / A.toEuclideanLin.singularValues n

private theorem smallest_pos (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (h : LinearIndependent 𝕜 A.col) :
    0 < A.toEuclideanLin.singularValues n :=
  (A.toEuclideanLin.injective_iff_forall_lt_finrank_singularValues_pos.mp
    (injective_of_col A h)) n (by simp)

private theorem total_pos (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (h : LinearIndependent 𝕜 A.col) :
    0 < rowEnergy A := lt_of_lt_of_le (mul_pos (by positivity) (pow_pos (smallest_pos A h) _))
      (energy_bounds A).1

private theorem pseudo_left (A : Matrix (Fin m) (Fin n) 𝕜) (h : LinearIndependent 𝕜 A.col) :
    ((Aᴴ * A)⁻¹ * Aᴴ) * A = 1 := by
  have hu : IsUnit (Aᴴ * A).det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    rw [← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective (Aᴴ * A).mulVecLin
    rw [← LinearMap.ker_eq_bot, A.ker_mulVecLin_conjTranspose_mul_self]
    exact LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff.mpr h)
  rw [Matrix.mul_assoc, nonsing_inv_mul _ hu]

private theorem condition_bounds (A : Matrix (Fin m) (Fin (n + 1)) 𝕜)
    (h : LinearIndependent 𝕜 A.col) :
    1 ≤ scaledCondition A / √(n + 1 : ℝ) ∧ scaledCondition A / √(n + 1 : ℝ) ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ *
        ‖((Aᴴ * A)⁻¹ * Aᴴ).toEuclideanLin.toContinuousLinearMap‖ := by
  let s := A.toEuclideanLin.singularValues n
  let P := (Aᴴ * A)⁻¹ * Aᴴ
  let N := ‖A.toEuclideanLin.toContinuousLinearMap‖
  let L := ‖P.toEuclideanLin.toContinuousLinearMap‖
  have hs : 0 < s := smallest_pos A h
  have hd : 0 < (n + 1 : ℝ) := by positivity
  have hd' := Real.sqrt_pos.mpr hd
  have hF := total_pos A h
  obtain ⟨z, hz, htz⟩ := least_attained A
  have hleft : P.toEuclideanLin (A.toEuclideanLin z) = z := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, pseudo_left A h,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hprod : 1 ≤ L * s := by
    have hh := P.toEuclideanLin.toContinuousLinearMap.le_opNorm (A.toEuclideanLin z)
    change ‖P.toEuclideanLin (A.toEuclideanLin z)‖ ≤ L * _ at hh
    simpa [hleft, hz, htz, s] using hh
  have hlow : √(n + 1 : ℝ) * s ≤ √(rowEnergy A) := by
    apply (Real.le_sqrt (mul_nonneg hd'.le hs.le) hF.le).mpr
    rw [mul_pow, Real.sq_sqrt hd.le]; exact (energy_bounds A).1
  have hupp : √(rowEnergy A) ≤ √(n + 1 : ℝ) * N := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · exact mul_nonneg hd'.le (norm_nonneg _)
    · rw [mul_pow, Real.sq_sqrt hd.le]; exact (energy_bounds A).2
  change 1 ≤ √(rowEnergy A) / s / _ ∧ √(rowEnergy A) / s / _ ≤ N * L
  constructor
  · apply (le_div_iff₀ hd').mpr
    rw [one_mul, le_div_iff₀ hs]; exact hlow
  · rw [div_le_iff₀ hd', div_le_iff₀ hs]
    calc √(rowEnergy A) ≤ √(n + 1 : ℝ) * N := hupp
         _ ≤ (N * L * √(n + 1 : ℝ)) * s := by
           calc _ = (√(n + 1 : ℝ) * N) * 1 := (mul_one _).symm
                _ ≤ (√(n + 1 : ℝ) * N) * (L * s) :=
                  mul_le_mul_of_nonneg_left hprod (mul_nonneg hd'.le (norm_nonneg _))
                _ = _ := by ring

private theorem rate_eq (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (h : LinearIndependent 𝕜 A.col) :
    1 - (scaledCondition A)⁻¹ ^ 2 = 1 - A.toEuclideanLin.singularValues n ^ 2 / rowEnergy A := by
  simp only [scaledCondition, inv_div, div_pow, Real.sq_sqrt (total_pos A h).le]

private theorem rate_nonneg (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (h : LinearIndependent 𝕜 A.col) :
    0 ≤ 1 - (scaledCondition A)⁻¹ ^ 2 := by
  rw [rate_eq A h, sub_nonneg, div_le_one (total_pos A h)]
  calc A.toEuclideanLin.singularValues n ^ 2 ≤
        (n + 1 : ℝ) * A.toEuclideanLin.singularValues n ^ 2 :=
         le_mul_of_one_le_left (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
       _ ≤ rowEnergy A := (energy_bounds A).1

private theorem one_column (A : Matrix (Fin m) (Fin 1) 𝕜) (h : LinearIndependent 𝕜 A.col) :
    scaledCondition A = 1 ∧ ∀ x y, expectedError A x 1 y = 0 := by
  obtain ⟨z, hz, ht⟩ := least_attained (n := 0) A
  have hc : ‖z 0‖ = 1 := by
    have hz' := congrArg (fun r : ℝ => r ^ 2) hz
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at hz'
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hz'
  have he : rowEnergy A = A.toEuclideanLin.singularValues 0 ^ 2 := by
    rw [← ht, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl; intro i _
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    change ‖star (A i 0)‖ ^ 2 = ‖∑ j, A i j * z j‖ ^ 2
    simp [norm_mul, hc, RCLike.star_def]
  have hs := smallest_pos (n := 0) A h
  have hκ : scaledCondition A = 1 := by
    rw [scaledCondition, he, Real.sqrt_sq hs.le, div_self hs.ne']
  refine ⟨hκ, fun x y => ?_⟩
  apply le_antisymm
  · simpa [hκ] using geometric A (total_pos A h) x _ (rate_nonneg A h) (rate_eq A h) 1 y
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (div_nonneg (sq_nonneg _) (total_pos A h).le) (sq_nonneg _)

private noncomputable def pathIterate (A : Matrix (Fin m) (Fin n) 𝕜) (b : V m)
    (k : ℕ) (f : Fin k → Fin m) (y : V n) :=
  (List.ofFn f).foldl (fun v i => step A b i v) y

private theorem path_succ (A : Matrix (Fin m) (Fin n) 𝕜) (b : V m)
    (k : ℕ) (f : Fin (k + 1) → Fin m) (y : V n) :
    pathIterate A b (k + 1) f y = pathIterate A b k (Fin.tail f) (step A b (f 0) y) := by
  rw [pathIterate, List.ofFn_succ]; rfl

private theorem sum_paths (A : Matrix (Fin m) (Fin n) 𝕜) (x : V n) (k : ℕ) (y : V n) :
    (∑ f : Fin k → Fin m, (∏ j, weight A (f j)) *
      ‖pathIterate A (A.toEuclideanLin x) k f y - x‖ ^ 2) = expectedError A x k y := by
  induction k generalizing y with
  | zero => simp [pathIterate, expectedError]
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin m)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, path_succ, Fin.tail_cons, Fin.cons_zero,
      Fin.prod_univ_succ, Fin.cons_succ, mul_assoc, ← Finset.mul_sum, ih, expectedError]

private theorem sum_weight (A : Matrix (Fin m) (Fin n) 𝕜) (hF : 0 < rowEnergy A) :
    ∑ i, weight A i = 1 := by
  simp only [weight, ← Finset.sum_div]
  exact div_self hF.ne'

private theorem zero_error (A : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) : expectedError A 0 k 0 = 0 := by
  induction k with
  | zero => simp [expectedError]
  | succ k ih => simp [expectedError, step, ih]

-- A padded diagonal matrix gives a sharp example for any admissible dimensions. Choosing
-- the weak coordinate for the initial error makes its first selection erase the entire error.
private noncomputable def pad (d : Fin n → ℝ) (r : ℕ) : Matrix (Fin (n + r)) (Fin n) 𝕜 :=
  Fin.append (diagonal (fun j => (d j : 𝕜))) (fun _ : Fin r => 0)

private theorem pad_left (d : Fin n → ℝ) (r : ℕ) (j : Fin n) :
    pad (𝕜 := 𝕜) d r (j.castAdd r) = diagonal (fun i => (d i : 𝕜)) j :=
  Fin.append_left _ _ _

private theorem pad_right (d : Fin n → ℝ) (r : ℕ) (j : Fin r) :
    pad (𝕜 := 𝕜) d r (j.natAdd n) = 0 := Fin.append_right _ _ _

private theorem normal_pad_left (d : Fin n → ℝ) (r : ℕ) (j : Fin n) :
    rowNormal (pad (𝕜 := 𝕜) d r) (j.castAdd r) = EuclideanSpace.single j (d j : 𝕜) := by
  unfold rowNormal; rw [pad_left]
  ext k
  by_cases hj : j = k <;> simp [hj,
    RCLike.star_def]

private theorem normal_pad_right (d : Fin n → ℝ) (r : ℕ) (j : Fin r) :
    rowNormal (pad (𝕜 := 𝕜) d r) (j.natAdd n) = 0 := by unfold rowNormal; rw [pad_right]; simp

private theorem pad_energy (d : Fin n → ℝ) (r : ℕ) :
    rowEnergy (pad (𝕜 := 𝕜) d r) = ∑ j, d j ^ 2 := by
  rw [rowEnergy, Fin.sum_univ_add]
  simp [normal_pad_left, normal_pad_right, PiLp.norm_single]

private theorem pad_apply (d : Fin n → ℝ) (r : ℕ) (z : V n) (j : Fin n) :
    (pad d r).toEuclideanLin z (j.castAdd r) = (d j : 𝕜) * z j := by
  change (pad d r (j.castAdd r)) ⬝ᵥ z.ofLp = _
  rw [pad_left]; exact Matrix.mulVec_diagonal _ _ j

private theorem norm_pad (d : Fin n → ℝ) (r : ℕ) (z : V n) :
    ‖(pad d r).toEuclideanLin z‖ ^ 2 = ∑ j, d j ^ 2 * ‖z j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
  have hz (j : Fin r) : (pad d r).toEuclideanLin z (j.natAdd n) = 0 := by
    rw [← inner_row, normal_pad_right, inner_zero_left]
  simp [pad_apply, hz, norm_mul, mul_pow]

private theorem sharp_example (n r : ℕ) (t : ℝ) (ht : √(n + 2 : ℝ) ≤ t) :
    ∃ (A : Matrix (Fin (n + 2 + r)) (Fin (n + 2)) 𝕜) (y : V (n + 2)),
      LinearIndependent 𝕜 A.col ∧ scaledCondition A = t ∧ ‖y‖ = 1 ∧
        ∀ k, expectedError A 0 k y = (1 - t⁻¹ ^ 2) ^ k := by
  let d : Fin (n + 2) → ℝ := fun j => if j = 0 then √(t ^ 2 - (n + 1)) else 1
  let A := pad (𝕜 := 𝕜) d r
  let j : Fin (n + 2) := Fin.last (n + 1)
  let y := EuclideanSpace.single j (1 : 𝕜)
  let i₀ := j.castAdd r
  have ht₀ : 0 < t := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) ht
  have ht₂ : (n + 2 : ℝ) ≤ t ^ 2 := (Real.sqrt_le_iff.mp ht).2
  have hd (i : Fin (n + 2)) : 1 ≤ d i := by
    dsimp [d]; split_ifs
    · apply (Real.le_sqrt (by norm_num) (by linarith)).mpr; linarith
    · rfl
  have hj : j ≠ 0 := by intro he; have hh := congrArg Fin.val he; simp [j] at hh
  have hdj : d j = 1 := ite_eq_right hj
  have hy : ‖y‖ = 1 := by simp [y, PiLp.norm_single]
  have hF : rowEnergy A = t ^ 2 := by
    rw [pad_energy, Fin.sum_univ_succ]
    simp [d, Real.sq_sqrt (by linarith : 0 ≤ t ^ 2 - (n + 1 : ℝ))]
  have hlo (v : V (n + 2)) : ‖v‖ ^ 2 ≤ ‖A.toEuclideanLin v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq v, norm_pad]
    apply Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (sq_nonneg _) ?_
    exact one_le_pow₀ (hd i)
  have hLI : LinearIndependent 𝕜 A.col := by
    rw [← Matrix.mulVec_injective_iff]
    intro u v huv
    funext i
    have hcomponent := congrFun huv (i.castAdd r)
    change (A.toEuclideanLin (WithLp.toLp 2 u)) (i.castAdd r) =
      (A.toEuclideanLin (WithLp.toLp 2 v)) (i.castAdd r) at hcomponent
    simp only [A, pad_apply] at hcomponent
    exact mul_left_cancel₀
      (RCLike.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (hd i)).ne') hcomponent
  have hAy : ‖A.toEuclideanLin y‖ ^ 2 = 1 := by
    rw [norm_pad]
    simp [y, PiLp.single_apply, hdj, apply_ite]
  have hs : A.toEuclideanLin.singularValues (n + 1) = 1 := by
    obtain ⟨z, hz, hAz⟩ := least_attained A
    have h1 := hlo z
    have h2 := least_bound A y
    rw [hz, hAz] at h1
    rw [hy, hAy] at h2
    nlinarith [A.toEuclideanLin.singularValues_nonneg (n + 1)]
  have hκ : scaledCondition A = t := by rw [scaledCondition, hF, hs, div_one, Real.sqrt_sq ht₀.le]
  have hw : weight A i₀ = t⁻¹ ^ 2 := by
    change ‖rowNormal A (j.castAdd r)‖ ^ 2 / rowEnergy A = _
    rw [normal_pad_left, hdj, hF]; simp [PiLp.norm_single, inv_pow]
  have hkill : step A (A.toEuclideanLin 0) i₀ y = 0 := by
    simp [step, i₀, A, map_zero, pad_apply, normal_pad_left, hdj, y,
      PiLp.norm_single]
  have hfix (i : Fin (n + 2 + r)) (hi : i ≠ i₀) : step A (A.toEuclideanLin 0) i y = y := by
    suffices hz : A.toEuclideanLin y i = 0 by simp [step, hz]
    revert hi
    refine Fin.addCases (fun l hl => ?_) (fun l _ => ?_) i
    · have hlj : l ≠ j := fun h => hl (congrArg (Fin.castAdd r) h)
      simp [A, pad_apply, y, hlj]
    · rw [← inner_row, normal_pad_right, inner_zero_left]
  refine ⟨A, y, hLI, hκ, hy, ?_⟩
  intro k; induction k with
  | zero => simp [expectedError, hy]
  | succ k ih =>
    have hFpos : 0 < rowEnergy A := by rw [hF]; positivity
    have hsum := Finset.sum_erase_add (s := Finset.univ) (f := weight A) (Finset.mem_univ i₀)
    rw [sum_weight A hFpos, hw] at hsum
    rw [expectedError, ← Finset.sum_erase_add _ _ (Finset.mem_univ i₀), hkill, zero_error,
      mul_zero, add_zero]
    calc _ = ∑ i ∈ Finset.univ.erase i₀, weight A i * (1 - t⁻¹ ^ 2) ^ k := by
             apply Finset.sum_congr rfl fun i hi => ?_
             rw [hfix i (Finset.mem_erase.mp hi).1, ih]
         _ = (1 - t⁻¹ ^ 2) ^ (k + 1) := by
           rw [← Finset.sum_mul, pow_succ' (1 - t⁻¹ ^ 2) k,
             show (∑ i ∈ Finset.univ.erase i₀, weight A i) = 1 - t⁻¹ ^ 2 by linarith]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- On any probability space the finite history has the iid product law. Integrating over
-- its atoms gives the same finite expectation used in the geometric induction.
private theorem integral_paths (A : Matrix (Fin m) (Fin n) 𝕜) (x y : V n)
    (I : ℕ → Ω → Fin m) (hm : ∀ j, Measurable (I j)) (hi : iIndepFun I μ)
    (hw : ∀ j i, μ ((I j) ⁻¹' {i}) = ENNReal.ofReal (weight A i)) (k : ℕ) :
    ∫ ω, ‖pathIterate A (A.toEuclideanLin x) k (fun j => I j ω) y - x‖ ^ 2 ∂μ =
      expectedError A x k y := by
  classical
  let X (ω : Ω) (j : Fin k) := I j ω
  let g (f : Fin k → Fin m) := ‖pathIterate A (A.toEuclideanLin x) k f y - x‖ ^ 2
  have hX : Measurable X := Measurable.of_eval fun j : Fin k => hm j
  have hg : Measurable g := measurable_of_countable g
  have hpre := hi.precomp (Fin.val_injective (n := k))
  have hmap : μ.map X = Measure.pi (fun j : Fin k => μ.map (I j)) :=
    hpre.map_fun_eq_pi_map (fun j => (hm j).aemeasurable)
  change (∫ ω, g (X ω) ∂μ) = _
  rw [← integral_map hX.aemeasurable hg.aestronglyMeasurable, hmap,
    integral_fintype (Integrable.of_finite), ← sum_paths A x k y]
  apply Finset.sum_congr rfl fun f _ => ?_
  change (Measure.pi (fun j : Fin k => μ.map (I j))).real {f} * g f = _ * g f
  congr 1
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl fun j _ => ?_
  rw [Measure.map_apply (hm j) (MeasurableSet.singleton _), hw,
    ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]

omit [IsProbabilityMeasure μ] in
private theorem ae_nonzero_rows (A : Matrix (Fin m) (Fin n) 𝕜) (I : ℕ → Ω → Fin m)
    (hw : ∀ j i, μ ((I j) ⁻¹' {i}) = ENNReal.ofReal (weight A i)) :
    ∀ᵐ ω ∂μ, ∀ j, rowNormal A (I j ω) ≠ 0 := by
  rw [ae_all_iff]
  intro j
  have h (i : Fin m) : ∀ᵐ ω ∂μ, rowNormal A i = 0 → I j ω ≠ i := by
    by_cases hi : rowNormal A i = 0
    · simp only [hi, true_implies]
      rw [ae_iff]
      simp only [not_not]
      change μ ((I j) ⁻¹' {i}) = 0
      simpa [weight, hi] using hw j i
    · exact Filter.Eventually.of_forall fun _ he => (hi he).elim
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact fun he => hω (I j ω) he rfl

private theorem first_exact (A : Matrix (Fin m) (Fin 1) 𝕜) (h : LinearIndependent 𝕜 A.col)
    (x y : V 1) (i : Fin m) (hi : rowNormal A i ≠ 0) : step A (A.toEuclideanLin x) i y = x := by
  have hsum := (one_column A h).2 x y
  change ∑ j, weight A j * ‖step A (A.toEuclideanLin x) j y - x‖ ^ 2 = 0 at hsum
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (div_nonneg (sq_nonneg _) (total_pos A h).le) (sq_nonneg _))).mp
    hsum i (Finset.mem_univ i)
  have hp : 0 < weight A i := div_pos (pow_pos (norm_pos_iff.mpr hi) 2) (total_pos A h)
  apply sub_eq_zero.mp
  simpa [hp.ne'] using hterm

/-- **Expected convergence of randomized Kaczmarz.** Let $A$ be a real or complex $m\times d$
matrix with $m\ge d\ge1$ and independent columns. Let $a_i$ be the conjugate transpose of row
$i$, let $F=(\sum_i\|a_i\|_2^2)^{1/2}$ be the Frobenius norm, and put
$\kappa=F/\sigma_{\min}(A)$. For the consistent system
$b=Ax$ with unique solution $x$, start at any $x_0$. Draw row indices independently, with
probability $p_i=\|a_i\|_2^2/F^2$. Each update sends $y$ to
$y+(b_i-(Ay)_i)a_i/\|a_i\|_2^2$, its orthogonal projection onto that equation's solution set.
Zero rows have weight zero and almost surely are never drawn. After $k$ draws,
$\mathbb E\|x_k-x\|_2^2\le (1-\kappa^{-2})^k\|x_0-x\|_2^2$.

Writing $A^+=(A^*A)^{-1}A^*$, one has $1\le\kappa/\sqrt d\le\|A\|_2\|A^+\|_2$.
For $d=1$, $\kappa=1$ and one update solves the system almost surely. For $d\ge2$ the bound
can be attained at every step simultaneously for any prescribed $t\ge\sqrt d$ for which
$m/t^2$ is an integer: there is a full-column-rank matrix of the same size with $\kappa=t$
and a unit initial error attaining equality.

Source: A. Zouzias and N. M. Freris, *Randomized Extended Kaczmarz for Solving Least Squares*,
SIAM Journal on Matrix Analysis and Applications 34 (2013), 773–793,
[DOI](https://doi.org/10.1137/120889897), read in
[arXiv:1205.5770v3](https://arxiv.org/pdf/1205.5770v3), §3, (2), p. 3, and §3.2, Algorithm 2
and Theorem 4, (3), p. 6. They give the squared-row-norm sampling rule and mean-square bound
for a consistent real system initialized in the row space, which is the whole space when the
columns are independent. The complex case, the formulation for arbitrary independent draws
with the stated marginals, the almost-sure zero-row exclusion, the condition-number comparison,
the one-column conclusion and the stated sharpness examples are proved here.
See also T. Strohmer and R. Vershynin, *A randomized Kaczmarz algorithm with exponential
convergence*, Journal of Fourier Analysis and Applications 15 (2009), 262–278. -/
theorem randomized_kaczmarz_converges_in_expectation {n r : ℕ}
    (A : Matrix (Fin (n + 1 + r)) (Fin (n + 1)) 𝕜) (hA : LinearIndependent 𝕜 A.col)
    (x x₀ : V (n + 1)) :
    let a (B : Matrix (Fin (n + 1 + r)) (Fin (n + 1)) 𝕜) (i : Fin (n + 1 + r)) : V (n + 1) :=
      WithLp.toLp 2 (star (B i))
    let F₂ (B : Matrix (Fin (n + 1 + r)) (Fin (n + 1)) 𝕜) := ∑ i, ‖a B i‖ ^ 2
    let p (B : Matrix (Fin (n + 1 + r)) (Fin (n + 1)) 𝕜) (i : Fin (n + 1 + r)) := ‖a B i‖ ^ 2 / F₂ B
    let κ (B : Matrix (Fin (n + 1 + r)) (Fin (n + 1)) 𝕜) :=
      √(F₂ B) / B.toEuclideanLin.singularValues n
    let update (B : Matrix (Fin (n + 1 + r)) (Fin (n + 1)) 𝕜) (b : V (n + 1 + r)) (y : V (n + 1))
        (i : Fin (n + 1 + r)) := y + ((b i - B.toEuclideanLin y i) / (‖a B i‖ ^ 2 : ℝ)) • a B i
    let run (B : Matrix (Fin (n + 1 + r)) (Fin (n + 1)) 𝕜) (b : V (n + 1 + r)) (y : V (n + 1))
        {k : ℕ} (f : Fin k → Fin (n + 1 + r)) := (List.ofFn f).foldl (update B b) y
    let b := A.toEuclideanLin x
    (∀ y, A.toEuclideanLin y = b ↔ y = x) ∧
      (∀ i y, update A b y i = x + (𝕜 ∙ a A i)ᗮ.starProjection (y - x) ∧
        (A.toEuclideanLin y i = b i ↔ y - x ∈ (𝕜 ∙ a A i)ᗮ)) ∧
      (∑ i, p A i = 1) ∧
      (1 ≤ κ A / √(n + 1 : ℝ) ∧ κ A / √(n + 1 : ℝ) ≤
        ‖A.toEuclideanLin.toContinuousLinearMap‖ *
          ‖((Aᴴ * A)⁻¹ * Aᴴ).toEuclideanLin.toContinuousLinearMap‖) ∧
      (∀ I : ℕ → Ω → Fin (n + 1 + r), (∀ j, Measurable (I j)) → iIndepFun I μ →
        (∀ j i, μ ((I j) ⁻¹' {i}) = ENNReal.ofReal (p A i)) →
        (∀ᵐ ω ∂μ, ∀ j, a A (I j ω) ≠ 0) ∧
        (∀ k : ℕ, (∫ ω, ‖run A b x₀ (fun j : Fin k => I j ω) - x‖ ^ 2 ∂μ) ≤
          (1 - (κ A)⁻¹ ^ 2) ^ k * ‖x₀ - x‖ ^ 2) ∧
        (n = 0 → κ A = 1 ∧ ∀ᵐ ω ∂μ, update A b x₀ (I 0 ω) = x)) ∧
      (0 < n → ∀ q : ℕ, 0 < q → (n + 1) * q ≤ n + 1 + r →
        let t := √(((n + 1 + r : ℕ) : ℝ) / q)
        ∃ (B : Matrix (Fin (n + 1 + r)) (Fin (n + 1)) 𝕜) (u : V (n + 1)),
          LinearIndependent 𝕜 B.col ∧ κ B = t ∧ ‖u‖ = 1 ∧
          ∀ k : ℕ, (∑ f : Fin k → Fin (n + 1 + r), (∏ j, p B (f j)) * ‖run B 0 u f‖ ^ 2) =
            (1 - t⁻¹ ^ 2) ^ k) := by
  intro a F₂ p κ update run b
  refine ⟨fun _ => (injective_of_col A hA).eq_iff, ?_, sum_weight A (total_pos A hA),
    condition_bounds A hA, ?_, ?_⟩
  · intro i y
    have h := sub_eq_iff_eq_add.mp (step_error A x y i)
    refine ⟨h.trans (add_comm ..), ?_⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right]
    change A.toEuclideanLin y i = b i ↔ inner 𝕜 (rowNormal A i) y - inner 𝕜 (rowNormal A i) x = 0
    rw [inner_row, inner_row, sub_eq_zero]
  · intro I hm hi hw
    have hae := ae_nonzero_rows A I hw
    refine ⟨hae, fun k => (integral_paths A x x₀ I hm hi hw k).le.trans
      (geometric A (total_pos A hA) x _ (rate_nonneg A hA) (rate_eq A hA) k x₀), ?_⟩
    rintro rfl
    refine ⟨(one_column A hA).1, ?_⟩
    filter_upwards [hae] with ω hω
    exact first_exact A hA x x₀ _ (hω 0)
  · intro hn q hq hsize t
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have ht : √(s + 2 : ℝ) ≤ t := by
      apply Real.sqrt_le_sqrt
      apply (le_div_iff₀ (by exact_mod_cast hq : 0 < (q : ℝ))).mpr
      exact_mod_cast hsize
    obtain ⟨B, u, hB, hκ, hu, h⟩ := sharp_example (𝕜 := 𝕜) s r t ht
    refine ⟨B, u, hB, hκ, hu, fun k => ?_⟩
    have hpath := (sum_paths B 0 k u).trans (h k)
    simp only [map_zero, sub_zero] at hpath
    exact hpath

end Matrix.RandomizedKaczmarz
