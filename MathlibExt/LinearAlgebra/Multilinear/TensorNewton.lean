/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.Jacobian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import MathlibExt.Algebra.MvPolynomial.RegularFunction

import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# A nonnegativity-preserving Newton iteration for multilinear systems

A Z-tensor has nonpositive off-diagonal entries. Every cluster point of a generated run for a
Z-tensor of order greater than two, with nonnegative right-hand side and both step parameters
in `(0, 1)`, solves the multilinear system. The component polynomials and the entries of the
Jacobian are related by evaluating the entries of `MvPolynomial.RegularFunction.Jacobian`.

This development is adapted from the upstream formalization of Xueli Bai, Hongjin He,
Chen Ling and Guanglu Zhou's paper *A nonnegativity preserving algorithm for multilinear
systems with nonsingular M-tensors*, arXiv:1811.09917v2, Algorithm 1 and Theorems 3.1–3.2
(`FormalizedPapers/LinearAlgebra/BaiEtAl2018/MultilinearSystems/Convergence.lean`).
The producer of the supplied legacy proof is unverified.

The nonsingular M-tensor corollaries use the paper's real-eigenpair convention. The standard
definition allows complex eigenpairs. For the nonnegative comparison tensor, tensor
Perron–Frobenius identifies the maximum absolute real eigenvalue with the standard radius.
That agreement is outside this formalization.

A generated run includes an initially feasible point and witnesses that both searches accept
at each nonterminal step. The results do not establish existence of such a run from an
arbitrary feasible start or general termination of both line searches. The positivity clause
of Theorem 3.1 is outside the formalized conclusion. The scalar library test has an empty
active set, so the nonempty active-index Newton branch is unexercised by that test.
-/

@[expose] public section

open Filter
open MetaMathlibExt (jacobianMatrix jacobianMatrix_apply)
open scoped BigOperators Topology Matrix

namespace MultilinearSystem

/-- A real tensor of order `m` and dimension `n`: `A i t` is the entry `a_{i t₂ ⋯ t_m}`. -/
abbrev Tensor (m n : ℕ) := Fin n → (Fin (m - 1) → Fin n) → ℝ

/-- The `i`th component of `A x^{m-1}`:
`(A x^{m-1})_i = ∑_{i₂, …, i_m} a_{i i₂ ⋯ i_m} x_{i₂} ⋯ x_{i_m}`. -/
def tensorValue {m n : ℕ} (A : Tensor m n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ t : Fin (m - 1) → Fin n, A i t * ∏ r : Fin (m - 1), x (t r)

/-- The regular function whose homogeneous components represent the tensor action. -/
noncomputable def tensorPolynomial {m n : ℕ} (A : Tensor m n) :
    MvPolynomial.RegularFunction ℝ (Fin n) (Fin n) :=
  fun i => ∑ t : Fin (m - 1) → Fin n, MvPolynomial.C (A i t) * ∏ r, MvPolynomial.X (t r)

/-- Evaluating the component polynomial gives the corresponding component of the tensor action. -/
theorem tensorValue_eq_eval {m n : ℕ} (A : Tensor m n) (x : Fin n → ℝ) (i : Fin n) :
    tensorValue A x i = MvPolynomial.eval x (tensorPolynomial A i) := by
  simp [tensorValue, tensorPolynomial]

/-- The component polynomials of an order-`m` tensor are homogeneous of degree `m - 1`. -/
theorem tensorPolynomial_isHomogeneous {m n : ℕ} (A : Tensor m n) (i : Fin n) :
    (tensorPolynomial A i).IsHomogeneous (m - 1) := by
  unfold tensorPolynomial
  apply MvPolynomial.IsHomogeneous.sum
  intro t _
  apply MvPolynomial.IsHomogeneous.C_mul
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun r => MvPolynomial.X (t r))
    (fun _ => 1) (fun r _ => MvPolynomial.isHomogeneous_X ℝ (t r))

/-- The unit tensor `I`: its entry `a_{i t₂ ⋯ t_m}` is `1` when `t₂ = ⋯ = t_m = i` and `0`
otherwise. -/
def tensorIdentity {m n : ℕ} : Tensor m n :=
  fun i t => if t = fun _ => i then 1 else 0

/-- `(λ, v)` is an eigenpair of `A` in the sense of the source (p. 2, after Qi and Lim):
`λ ∈ ℝ`, `v ∈ ℝ^n \ {0}` and `A v^{m-1} = λ v^{[m-1]}`, where `(v^{[m-1]})_i = v_i^{m-1}`. -/
def IsRealEigenpair {m n : ℕ} (A : Tensor m n) (l : ℝ) (v : Fin n → ℝ) : Prop :=
  v ≠ 0 ∧ ∀ i, tensorValue A v i = l * v i ^ (m - 1)

/-- `ρ` is the attained maximum of the absolute values of the real eigenvalues of `A`. -/
def IsRealSpectralRadius {m n : ℕ} (A : Tensor m n) (ρ : ℝ) : Prop :=
  IsGreatest {a : ℝ | ∃ (l : ℝ) (v : Fin n → ℝ), IsRealEigenpair A l v ∧ a = |l|} ρ

/-- Definition 1.1 (i): a Z-tensor has all off-diagonal entries non-positive. -/
def IsZTensor {m n : ℕ} (A : Tensor m n) : Prop :=
  ∀ i t, t ≠ (fun _ => i) → A i t ≤ 0

/-- A nonsingular M-tensor has the form `s I - B` with entrywise nonnegative `B` and `s`
strictly above the attained maximum of the absolute values of the real eigenvalues of `B`. -/
def IsNonsingularMTensor {m n : ℕ} (A : Tensor m n) : Prop :=
  ∃ (s ρ : ℝ) (B : Tensor m n), (∀ i t, 0 ≤ B i t) ∧ IsRealSpectralRadius B ρ ∧ ρ < s ∧
    ∀ i t, A i t = s * tensorIdentity i t - B i t

/-- The map `F(x) = A x^{m-1} - b` of equation (3.1). -/
def systemResidual {m n : ℕ} (A : Tensor m n) (b x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => tensorValue A x i - b i

/-- Subtracting the constant right-hand side from the component polynomial gives the residual. -/
theorem systemResidual_apply_eq_eval {m n : ℕ} (A : Tensor m n) (b x : Fin n → ℝ) (i : Fin n) :
    systemResidual A b x i =
      MvPolynomial.eval x (tensorPolynomial A i - MvPolynomial.C (b i)) := by
  simp [systemResidual, tensorValue_eq_eval]

private lemma hasDerivAt_eval_update {n : ℕ} (x : Fin n → ℝ) (j : Fin n)
    (p : MvPolynomial (Fin n) ℝ) :
    HasDerivAt (fun t => MvPolynomial.eval (Function.update x j t) p)
      (MvPolynomial.eval x (MvPolynomial.pderiv j p)) (x j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (x j) a
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    have hX : HasDerivAt (fun t => Function.update x j t i)
        (MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.X i))) (x j) := by
      by_cases h : i = j
      · subst i
        simpa using hasDerivAt_id' (x j)
      · simpa [Function.update_of_ne h, MvPolynomial.pderiv_X_of_ne h] using
          hasDerivAt_const (x j) (x i)
    simpa only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X,
      Function.update_eq_self] using hp.fun_mul hX

private lemma add_smul_single_eq_update {n : ℕ} (x : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    x + t • Pi.single j (1 : ℝ) = Function.update x j (x j + t) := by
  funext k
  by_cases hk : k = j
  · subst k
    simp
  · simp [hk, Function.update_of_ne]

private lemma jacobianMatrix_apply_eq_deriv_update {n k : ℕ}
    (f : (Fin n → ℝ) → (Fin k → ℝ)) (x : Fin n → ℝ) (i : Fin k) (j : Fin n) :
    jacobianMatrix f x i j = deriv (fun t => f (Function.update x j t) i) (x j) := by
  simp only [jacobianMatrix_apply, add_smul_single_eq_update]
  simpa only [add_zero] using
    deriv_comp_const_add (fun a => f (Function.update x j a) i) (x j) (0 : ℝ)

/-- The residual Jacobian is obtained by evaluating the entries of the regular function's
polynomial Jacobian. The constant right-hand side contributes zero to the derivative. -/
theorem jacobianMatrix_eq_map_regularFunctionJacobian {m n : ℕ}
    (A : Tensor m n) (b x : Fin n → ℝ) :
    jacobianMatrix (systemResidual A b) x =
      (MvPolynomial.RegularFunction.Jacobian (tensorPolynomial A)).map (MvPolynomial.eval x) := by
  funext i j
  rw [jacobianMatrix_apply_eq_deriv_update, Matrix.map_apply, MvPolynomial.RegularFunction.Jacobian_apply]
  have h := (hasDerivAt_eval_update x j (tensorPolynomial A i)).sub_const (b i)
  simpa only [systemResidual, tensorValue_eq_eval] using h.deriv

/-- The index set `I_k = {i | F_i(x) > 0} \ {j}` of Step 3. -/
noncomputable def activeIndices {m n : ℕ} (A : Tensor m n) (b x : Fin n → ℝ)
    (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 0 < systemResidual A b x i ∧ i ≠ j)

/-- The active indices are the coordinates with positive residual other than the selected index. -/
theorem mem_activeIndices {m n : ℕ} (A : Tensor m n) (b x : Fin n → ℝ) (j i : Fin n) :
    i ∈ activeIndices A b x j ↔ 0 < systemResidual A b x i ∧ i ≠ j := by
  simp [activeIndices]

/-- The principal submatrix `[F'(x)]_{I_k I_k}` of Step 10. -/
noncomputable def restrictedJacobian {m n : ℕ} (A : Tensor m n)
    (b x : Fin n → ℝ) (j : Fin n) :
    Matrix ↥(activeIndices A b x j) ↥(activeIndices A b x j) ℝ :=
  (jacobianMatrix (systemResidual A b) x).submatrix Subtype.val Subtype.val

/-- The Newton direction `d` of Step 10, equation (3.2): `d_{I_k} = -[F'(x)]_{I_k I_k}⁻¹ F_{I_k}(x)`
and `d_i = 0` off `I_k`. For a singular restricted Jacobian this uses Mathlib's totalized
matrix inverse, which is zero. -/
noncomputable def newtonDirection {m n : ℕ} (A : Tensor m n)
    (b x : Fin n → ℝ) (j : Fin n) : Fin n → ℝ := by
  classical
  exact fun i => if h : i ∈ activeIndices A b x j then
    -((restrictedJacobian A b x j)⁻¹ *ᵥ
      (fun l : ↥(activeIndices A b x j) => systemResidual A b x l)) ⟨i, h⟩
    else 0

/-- The Step 7 trial point `(x_1, …, x_j + t d_j, …, x_n)` with `d_j = -x_j`. -/
def coordinateTrial {n : ℕ} (x : Fin n → ℝ) (j : Fin n) (t : ℝ) : Fin n → ℝ :=
  Function.update x j ((1 - t) * x j)

/-- A step either stays at a zero residual or updates the selected coordinate and the active
coordinates using the least accepted exponent in each line search. Coordinates with zero residual
are kept. -/
def IterationStep {m n : ℕ} (A : Tensor m n) (b : Fin n → ℝ)
    (delta₁ delta₂ : ℝ) (x y : Fin n → ℝ) : Prop :=
  (systemResidual A b x = 0 ∧ y = x) ∨
  (systemResidual A b x ≠ 0 ∧ ∃ (j : Fin n) (p q : ℕ),
    (∀ i, systemResidual A b x i ≤ systemResidual A b x j) ∧
    IsLeast {r : ℕ | 0 ≤ systemResidual A b (coordinateTrial x j (delta₁ ^ r)) j} p ∧
    IsLeast {r : ℕ | ∀ i ∈ activeIndices A b x j,
      0 ≤ systemResidual A b (x + (delta₂ ^ r) • newtonDirection A b x j) i} q ∧
    y j = (1 - delta₁ ^ p) * x j ∧
    (∀ i ∈ activeIndices A b x j,
      y i = (x + (delta₂ ^ q) • newtonDirection A b x j) i) ∧
    ∀ i, systemResidual A b x i = 0 → y i = x i)

/-- `x` is a sequence generated by Algorithm 1 with parameters `δ₁, δ₂`: Step 1 starts from
`x⁰ ≥ 0` with `F(x⁰) ≥ 0`, and consecutive iterates are related by `IterationStep`. -/
def GeneratedSequence {m n : ℕ} (A : Tensor m n) (b : Fin n → ℝ)
    (delta₁ delta₂ : ℝ) (x : ℕ → Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x 0 i) ∧ (∀ i, 0 ≤ systemResidual A b (x 0) i) ∧
    ∀ k, IterationStep A b delta₁ delta₂ (x k) (x (k + 1))

/-- A nonsingular M-tensor is a Z-tensor: its off-diagonal entries are `-b_{i t} ≤ 0`. -/
theorem IsNonsingularMTensor.isZTensor {m n : ℕ} {A : Tensor m n}
    (hA : IsNonsingularMTensor A) : IsZTensor A := by
  obtain ⟨s, _, B, hB, _, _, heq⟩ := hA
  intro i t ht
  rw [heq, tensorIdentity, ite_eq_right ht, mul_zero, zero_sub]
  exact neg_nonpos.mpr (hB i t)

private lemma value_nonpos_at_zero {m n : ℕ} {A : Tensor m n}
    (hm : 0 < m - 1)
    (hZ : IsZTensor A)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {i : Fin n} (hi : x i = 0) :
    tensorValue A x i ≤ 0 := by
  classical
  apply Finset.sum_nonpos
  intro t _
  by_cases ht : t = fun _ => i
  · simp [ht, hi, ne_of_gt hm]
  · exact mul_nonpos_of_nonpos_of_nonneg (hZ i t ht)
      (Finset.prod_nonneg (fun r _ => hx (t r)))

private lemma coordinate_pos {m n : ℕ} {A : Tensor m n} (hm : 0 < m - 1)
    (hZ : IsZTensor A)
    {b x : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) (hx : ∀ i, 0 ≤ x i)
    {i : Fin n} (hi : 0 < systemResidual A b x i) : 0 < x i := by
  apply lt_of_le_of_ne (hx i)
  intro hz
  have hv := value_nonpos_at_zero hm hZ hx hz.symm
  have hbi := hb i
  change 0 < tensorValue A x i - b i at hi
  linarith

private lemma residual_other_antitone {m n : ℕ} {A : Tensor m n}
    (hZ : IsZTensor A)
    (b : Fin n → ℝ) {x y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hyx : ∀ i, y i ≤ x i) {i : Fin n} (hi : y i = x i) :
    systemResidual A b x i ≤ systemResidual A b y i := by
  classical
  apply sub_le_sub_right
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : t = fun _ => i
  · simp [ht, hi]
  · exact mul_le_mul_of_nonpos_left
      (Finset.prod_le_prod₀ (fun r _ => hy (t r)) (fun r _ => hyx (t r)))
      (hZ i t ht)

private def tensorJacobian {m n : ℕ} (A : Tensor m n) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ t : Fin (m - 1) → Fin n, ∑ r : Fin (m - 1),
    if t r = j then A i t * ∏ s ∈ Finset.univ.erase r, x (t s) else 0

private lemma jacobian_formula {m n : ℕ} (A : Tensor m n) (b x : Fin n → ℝ) :
    jacobianMatrix (systemResidual A b) x = tensorJacobian A x := by
  classical
  funext i j
  let c : (Fin (m - 1) → Fin n) → ℝ := fun t =>
    A i t * ∑ r : Fin (m - 1),
      (∏ s ∈ Finset.univ.erase r, x (t s)) * (if t r = j then 1 else 0)
  have hd (t : Fin (m - 1) → Fin n) :
      HasDerivAt (fun a => A i t * ∏ r : Fin (m - 1),
        Function.update x j a (t r)) (c t) (x j) := by
    have hf (r : Fin (m - 1)) :
        HasDerivAt (fun a => Function.update x j a (t r))
          (if t r = j then 1 else 0) (x j) := by
      by_cases hr : t r = j
      · simpa only [hr, Function.update_self, ite_true] using (hasDerivAt_id' (x j))
      · simpa [Function.update_of_ne hr, hr] using (hasDerivAt_const (x j) (x (t r)))
    simpa [c, smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun r _ => hf r)).const_mul (A i t)
  have hdF := (HasDerivAt.fun_sum (u := Finset.univ) (fun t _ => hd t)).sub_const (b i)
  rw [jacobianMatrix_apply_eq_deriv_update]
  rw [show deriv (fun a => systemResidual A b (Function.update x j a) i) (x j) = ∑ t, c t
    from hdF.deriv]
  unfold tensorJacobian c
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : t r = j <;> simp [h]

private lemma jacobian_offDiagonal {m n : ℕ} {A : Tensor m n}
    (hZ : IsZTensor A)
    (b : Fin n → ℝ) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    {i j : Fin n} (hij : i ≠ j) : jacobianMatrix (systemResidual A b) x i j ≤ 0 := by
  classical
  rw [jacobian_formula]
  apply Finset.sum_nonpos
  intro t _
  apply Finset.sum_nonpos
  intro r _
  split_ifs with h
  · apply mul_nonpos_of_nonpos_of_nonneg
    · apply hZ
      intro ht
      apply hij
      simpa [ht] using h
    · exact Finset.prod_nonneg (fun s _ => hx (t s))
  · exact le_rfl

private lemma jacobian_euler {m n : ℕ} (A : Tensor m n) (b x : Fin n → ℝ) (i : Fin n) :
    ∑ j, jacobianMatrix (systemResidual A b) x i j * x j = (m - 1 : ℕ) * tensorValue A x i := by
  classical
  rw [jacobian_formula]
  unfold tensorJacobian
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    ∑ t : Fin (m - 1) → Fin n, ∑ j : Fin n, ∑ r : Fin (m - 1),
        (if t r = j then A i t * ∏ s ∈ Finset.univ.erase r, x (t s) else 0) * x j =
        ∑ t : Fin (m - 1) → Fin n, ∑ r : Fin (m - 1),
          A i t * ∏ s : Fin (m - 1), x (t s) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ r)]
    _ = (m - 1 : ℕ) * tensorValue A x i := by
      simp [tensorValue, Finset.mul_sum]

private lemma matrix_nonneg_of_mulVec_nonneg {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (w : ι → ℝ)
    (hZ : ∀ i j, i ≠ j → M i j ≤ 0)
    (hw : ∀ i, 0 < w i) (hMw : ∀ i, 0 < (M *ᵥ w) i)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ (M *ᵥ v) i) : ∀ i, 0 ≤ v i := by
  classical
  by_contra h
  obtain ⟨k, hk⟩ := not_forall.mp h
  have hvk : v k < 0 := lt_of_not_ge hk
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun j => v j / w j) ⟨k, Finset.mem_univ k⟩
  let r := v i / w i
  have hr : r < 0 := lt_of_le_of_lt (hmin k (Finset.mem_univ k))
    (div_neg_of_neg_of_pos hvk (hw k))
  have hri : r * w i = v i := div_mul_cancel₀ _ (ne_of_gt (hw i))
  have hrv (j : ι) : r * w j ≤ v j :=
    (le_div_iff₀ (hw j)).mp (hmin j (Finset.mem_univ j))
  have hsum : (M *ᵥ v) i ≤ r * (M *ᵥ w) i := by
    change ∑ j, M i j * v j ≤ r * ∑ j, M i j * w j
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · subst j
      rw [← hri]
      exact le_of_eq (by ring)
    · calc
        M i j * v j ≤ M i j * (r * w j) :=
          mul_le_mul_of_nonpos_left (hrv j) (hZ i j hij)
        _ = r * (M i j * w j) := by ring
  have hneg : r * (M *ᵥ w) i < 0 := mul_neg_of_neg_of_pos hr (hMw i)
  exact (not_lt_of_ge (hv i)) (hsum.trans_lt hneg)

private lemma matrix_isUnit_of_positive_vector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (w : ι → ℝ)
    (hZ : ∀ i j, i ≠ j → M i j ≤ 0)
    (hw : ∀ i, 0 < w i) (hMw : ∀ i, 0 < (M *ᵥ w) i) : IsUnit M := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v u h
  have hsub : M *ᵥ (v - u) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  have hsub' : M *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  have h₁ := matrix_nonneg_of_mulVec_nonneg M w hZ hw hMw (v - u)
    (fun i => by rw [hsub]; exact le_rfl)
  have h₂ := matrix_nonneg_of_mulVec_nonneg M w hZ hw hMw (u - v)
    (fun i => by rw [hsub']; exact le_rfl)
  funext i
  exact le_antisymm (sub_nonneg.mp (h₂ i)) (sub_nonneg.mp (h₁ i))

private lemma restricted_euler_bound {m n : ℕ} {A : Tensor m n}
    (hZ : IsZTensor A)
    (b : Fin n → ℝ) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (j : Fin n)
    (i : ↥(activeIndices A b x j)) :
    (m - 1 : ℕ) * tensorValue A x i ≤
      (restrictedJacobian A b x j *ᵥ (fun l : ↥(activeIndices A b x j) => x l)) i := by
  classical
  rw [← jacobian_euler A b x i]
  change (∑ l, jacobianMatrix (systemResidual A b) x i l * x l) ≤
    ∑ l : ↥(activeIndices A b x j), jacobianMatrix (systemResidual A b) x i l * x l
  calc
    (∑ l, jacobianMatrix (systemResidual A b) x i l * x l) ≤
        ∑ l ∈ activeIndices A b x j, jacobianMatrix (systemResidual A b) x i l * x l := by
      apply Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ _)
      intro l _ hl
      have hil : (i : Fin n) ≠ l := by
        intro h
        apply hl
        rw [← h]
        exact i.property
      exact mul_nonpos_of_nonpos_of_nonneg (jacobian_offDiagonal hZ b hx hil) (hx l)
    _ = _ := Finset.sum_subtype (activeIndices A b x j) (fun _ => Iff.rfl)
      (fun l => jacobianMatrix (systemResidual A b) x i l * x l)

private lemma newtonDirection_bounds {m n : ℕ} {A : Tensor m n} (hm : 2 < m)
    (hZ : IsZTensor A)
    {b x : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) (hx : ∀ i, 0 ≤ x i)
    (j : Fin n) : ∀ i, -x i ≤ newtonDirection A b x j i ∧
      newtonDirection A b x j i ≤ 0 := by
  classical
  let I := activeIndices A b x j
  let M := restrictedJacobian A b x j
  let w : ↥I → ℝ := fun i => x i
  let f : ↥I → ℝ := fun i => systemResidual A b x i
  have hmpos : 0 < m - 1 := Nat.sub_pos_of_lt (lt_trans (by exact Nat.one_lt_two) hm)
  have hmone : (1 : ℝ) ≤ (m - 1 : ℕ) := by
    exact_mod_cast hmpos
  have hMZ : ∀ i l, i ≠ l → M i l ≤ 0 := by
    intro i l hil
    exact jacobian_offDiagonal hZ b hx (fun h => hil (Subtype.ext h))
  have hw : ∀ i, 0 < w i := by
    intro i
    exact coordinate_pos hmpos hZ hb hx ((mem_activeIndices A b x j i).mp i.property).1
  have hf : ∀ i, 0 < f i := by
    intro i
    exact ((mem_activeIndices A b x j i).mp i.property).1
  have hMf : ∀ i, f i ≤ (M *ᵥ w) i := by
    intro i
    have hbi := hb i
    have hfi := hf i
    have hbnd := restricted_euler_bound hZ b hx j i
    have hvalue : 0 ≤ tensorValue A x i := by
      change 0 < tensorValue A x i - b i at hfi
      linarith
    have hh := mul_le_mul_of_nonneg_right hmone hvalue
    change tensorValue A x i - b i ≤ _
    change (m - 1 : ℕ) * tensorValue A x i ≤ (M *ᵥ w) i at hbnd
    linarith
  have hMw : ∀ i, 0 < (M *ᵥ w) i := fun i => (hf i).trans_le (hMf i)
  have hunit : IsUnit M := matrix_isUnit_of_positive_vector M w hMZ hw hMw
  let u := M⁻¹ *ᵥ f
  have hMu : M *ᵥ u = f := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M
      ((Matrix.isUnit_iff_isUnit_det M).mp hunit), Matrix.one_mulVec]
  have hu : ∀ i, 0 ≤ u i := matrix_nonneg_of_mulVec_nonneg M w hMZ hw hMw u
    (fun i => by rw [hMu]; exact (hf i).le)
  have hwu : ∀ i, 0 ≤ (w - u) i := matrix_nonneg_of_mulVec_nonneg M w hMZ hw hMw
    (w - u) (fun i => by
      rw [Matrix.mulVec_sub, hMu]
      exact sub_nonneg.mpr (hMf i))
  intro i
  by_cases hi : i ∈ activeIndices A b x j
  · have hui := hu ⟨i, hi⟩
    have hwui := hwu ⟨i, hi⟩
    change 0 ≤ x i - u ⟨i, hi⟩ at hwui
    have hd : newtonDirection A b x j i = -u ⟨i, hi⟩ := by
      simp [newtonDirection, hi, u, M, f, I]
    rw [hd]
    constructor <;> linarith
  · simp [newtonDirection, hi, hx i]

private lemma newtonTrial_bounds {m n : ℕ} {A : Tensor m n} (hm : 2 < m)
    (hZ : IsZTensor A)
    {b x : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) (hx : ∀ i, 0 ≤ x i)
    (j : Fin n) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∀ i, 0 ≤ (x + t • newtonDirection A b x j) i ∧
      (x + t • newtonDirection A b x j) i ≤ x i := by
  intro i
  obtain ⟨hdlow, hdup⟩ := newtonDirection_bounds hm hZ hb hx j i
  have htd : newtonDirection A b x j i ≤ t * newtonDirection A b x j i := by
    simpa using mul_le_mul_of_nonpos_right ht₁ hdup
  have htd₀ := mul_nonpos_of_nonneg_of_nonpos ht₀ hdup
  change 0 ≤ x i + t * newtonDirection A b x j i ∧
    x i + t * newtonDirection A b x j i ≤ x i
  constructor <;> linarith

private lemma coordinateTrial_bounds {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (j : Fin n) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∀ i, 0 ≤ coordinateTrial x j t i ∧ coordinateTrial x j t i ≤ x i := by
  intro i
  by_cases hi : i = j
  · subst i
    simp only [coordinateTrial, Function.update_self]
    exact ⟨mul_nonneg (sub_nonneg.mpr ht₁) (hx j),
      (mul_le_mul_of_nonneg_right (sub_le_self 1 ht₀) (hx j)).trans_eq (one_mul _)⟩
  · simp [coordinateTrial, Function.update_of_ne hi, hx i]

private lemma step_preserves {m n : ℕ} {A : Tensor m n} (hm : 2 < m)
    (hZ : IsZTensor A)
    {b x y : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) (hx : ∀ i, 0 ≤ x i)
    (hF : ∀ i, 0 ≤ systemResidual A b x i) {delta₁ delta₂ : ℝ}
    (hd₁ : 0 < delta₁ ∧ delta₁ < 1) (hd₂ : 0 < delta₂ ∧ delta₂ < 1)
    (hs : IterationStep A b delta₁ delta₂ x y) :
    (∀ i, 0 ≤ y i) ∧ (∀ i, y i ≤ x i) ∧ (∀ i, 0 ≤ systemResidual A b y i) := by
  classical
  rcases hs with ⟨_, rfl⟩ | ⟨_, j, p, q, _, hp, hq, hyj, hyI, hyzero⟩
  · exact ⟨hx, fun _ => le_rfl, hF⟩
  let c := coordinateTrial x j (delta₁ ^ p)
  let z := x + (delta₂ ^ q) • newtonDirection A b x j
  have hc : ∀ i, 0 ≤ c i ∧ c i ≤ x i :=
    coordinateTrial_bounds hx j (pow_nonneg hd₁.1.le p) (pow_le_one₀ hd₁.1.le hd₁.2.le)
  have hz : ∀ i, 0 ≤ z i ∧ z i ≤ x i :=
    newtonTrial_bounds hm hZ hb hx j (pow_nonneg hd₂.1.le q) (pow_le_one₀ hd₂.1.le hd₂.2.le)
  have hycj : y j = c j := by simpa [c, coordinateTrial] using hyj
  have hy : ∀ i, 0 ≤ y i ∧ y i ≤ x i := by
    intro i
    by_cases hij : i = j
    · subst i
      rw [hycj]
      exact hc j
    · by_cases hi : 0 < systemResidual A b x i
      · rw [hyI i ((mem_activeIndices A b x j i).mpr ⟨hi, hij⟩)]
        exact hz i
      · have hzero : systemResidual A b x i = 0 := le_antisymm (le_of_not_gt hi) (hF i)
        rw [hyzero i hzero]
        exact ⟨hx i, le_rfl⟩
  refine ⟨fun i => (hy i).1, fun i => (hy i).2, ?_⟩
  intro i
  by_cases hij : i = j
  · subst i
    have hyc : ∀ l, y l ≤ c l := by
      intro l
      by_cases hl : l = j
      · subst l
        exact hycj.le
      · simpa [c, coordinateTrial, Function.update_of_ne hl] using (hy l).2
    exact hp.1.trans (residual_other_antitone hZ b (fun l => (hy l).1) hyc hycj)
  · by_cases hi : 0 < systemResidual A b x i
    · have himem := (mem_activeIndices A b x j i).mpr ⟨hi, hij⟩
      have hyz : ∀ l, y l ≤ z l := by
        intro l
        by_cases hl : l ∈ activeIndices A b x j
        · exact (hyI l hl).le
        · simpa [z, newtonDirection, hl] using (hy l).2
      exact (hq.1 i himem).trans
        (residual_other_antitone hZ b (fun l => (hy l).1) hyz (hyI i himem))
    · have hzero : systemResidual A b x i = 0 := le_antisymm (le_of_not_gt hi) (hF i)
      rw [← hzero]
      exact residual_other_antitone hZ b (fun l => (hy l).1) (fun l => (hy l).2)
        (hyzero i hzero)

private lemma sequence_feasible {m n : ℕ} {A : Tensor m n} (hm : 2 < m)
    (hZ : IsZTensor A) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i)
    {delta₁ delta₂ : ℝ} (hd₁ : 0 < delta₁ ∧ delta₁ < 1)
    (hd₂ : 0 < delta₂ ∧ delta₂ < 1) {x : ℕ → Fin n → ℝ}
    (hx : GeneratedSequence A b delta₁ delta₂ x) :
    ∀ k, (∀ i, 0 ≤ x k i) ∧ (∀ i, 0 ≤ systemResidual A b (x k) i) := by
  intro k
  induction k with
  | zero => exact ⟨hx.1, hx.2.1⟩
  | succ k ih =>
      have hs := step_preserves hm (hZ) hb ih.1 ih.2 hd₁ hd₂ (hx.2.2 k)
      exact ⟨hs.1, hs.2.2⟩

private lemma residual_continuous {m n : ℕ} (A : Tensor m n) (b : Fin n → ℝ) (i : Fin n) :
    Continuous (fun x => systemResidual A b x i) := by
  apply Continuous.sub _ continuous_const
  apply continuous_finsetSum
  intro t _
  apply Continuous.mul continuous_const
  exact continuous_finsetProd _ (fun r _ => continuous_apply (t r))

private lemma coordinateTrial_continuous {n : ℕ} (j : Fin n) (t : ℝ) :
    Continuous (fun x : Fin n → ℝ => coordinateTrial x j t) := by
  apply continuous_pi
  intro i
  by_cases hi : i = j
  · subst i
    simpa only [coordinateTrial, Function.update_self] using
      (continuous_const.fun_mul (continuous_apply j) :
        Continuous (fun x : Fin n → ℝ => (1 - t) * x j))
  · simpa only [coordinateTrial, Function.update_of_ne hi] using continuous_apply i

private lemma small_trial_accepted {m n : ℕ} (A : Tensor m n) (b x : Fin n → ℝ)
    (i : Fin n) (hi : 0 < systemResidual A b x i) {delta : ℝ}
    (hd : 0 < delta ∧ delta < 1) :
    ∃ p : ℕ, 0 < systemResidual A b (coordinateTrial x i (delta ^ p)) i := by
  have ht : Tendsto (fun p : ℕ => coordinateTrial x i (delta ^ p)) atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hj : j = i
    · subst j
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hd.1.le hd.2
      simpa [coordinateTrial] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).mul_const (x i)
    · simpa only [coordinateTrial, Function.update_of_ne hj] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => x j) atTop (𝓝 (x j)))
  exact (((residual_continuous A b i).tendsto x).comp ht |>.eventually
    (Ioi_mem_nhds hi)).exists

private lemma sequence_converges {m n : ℕ} {A : Tensor m n} (hm : 2 < m)
    (hZ : IsZTensor A) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i)
    {delta₁ delta₂ : ℝ} (hd₁ : 0 < delta₁ ∧ delta₁ < 1)
    (hd₂ : 0 < delta₂ ∧ delta₂ < 1) {x : ℕ → Fin n → ℝ}
    (hx : GeneratedSequence A b delta₁ delta₂ x) :
    ∃ xStar : Fin n → ℝ, Tendsto x atTop (𝓝 xStar) := by
  have hfeas := sequence_feasible hm hZ hb hd₁ hd₂ hx
  have hanti (i : Fin n) : Antitone (fun k => x k i) := by
    apply antitone_nat_of_succ_le
    intro k
    exact (step_preserves hm hZ hb (hfeas k).1 (hfeas k).2
      hd₁ hd₂ (hx.2.2 k)).2.1 i
  have hbdd (i : Fin n) : BddBelow (Set.range (fun k => x k i)) := by
    refine ⟨0, ?_⟩
    rintro a ⟨k, rfl⟩
    exact (hfeas k).1 i
  exact ⟨fun i => ⨅ k, x k i,
    tendsto_pi_nhds.mpr (fun i => tendsto_atTop_ciInf (hanti i) (hbdd i))⟩

private lemma sequence_tendsto_of_cluster {m n : ℕ} {A : Tensor m n} (hm : 2 < m)
    (hZ : IsZTensor A) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i)
    {delta₁ delta₂ : ℝ} (hd₁ : 0 < delta₁ ∧ delta₁ < 1)
    (hd₂ : 0 < delta₂ ∧ delta₂ < 1) {x : ℕ → Fin n → ℝ}
    (hx : GeneratedSequence A b delta₁ delta₂ x) {xStar : Fin n → ℝ}
    (hlim : MapClusterPt xStar atTop x) : Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨y, hy⟩ := sequence_converges hm hZ hb hd₁ hd₂ hx
  have heq : xStar = y := eq_of_nhds_neBot (hlim.clusterPt.mono hy).neBot
  rwa [heq]

/-- Generalization of Theorem 3.2: for `m > 2`, a Z-tensor `A`, `b ≥ 0`, and both step
parameters in `(0, 1)`, every cluster point of a sequence generated by Algorithm 1 has zero
residual, `systemResidual A b xStar = 0`. The nonsingular M-tensor hypothesis is weakened to the
Z-tensor hypothesis (Definition 1.1 (i)) and the limit to an arbitrary cluster point. -/
theorem systemResidual_eq_zero_of_mapClusterPt_of_isZTensor {m n : ℕ} (hm : 2 < m)
    (A : Tensor m n) (b : Fin n → ℝ) (hZ : IsZTensor A)
    (hb : ∀ i, 0 ≤ b i) (delta₁ delta₂ : ℝ)
    (hd₁ : 0 < delta₁ ∧ delta₁ < 1) (hd₂ : 0 < delta₂ ∧ delta₂ < 1)
    (x : ℕ → Fin n → ℝ) (hx : GeneratedSequence A b delta₁ delta₂ x)
    (xStar : Fin n → ℝ) (hlim : MapClusterPt xStar atTop x) :
    systemResidual A b xStar = 0 := by
  classical
  have hconv := sequence_tendsto_of_cluster hm hZ hb hd₁ hd₂ hx hlim
  have hfeas := sequence_feasible hm hZ hb hd₁ hd₂ hx
  have hxi (i : Fin n) : Tendsto (fun k => x k i) atTop (𝓝 (xStar i)) :=
    (tendsto_pi_nhds.mp hconv) i
  have hFi (i : Fin n) : Tendsto (fun k => systemResidual A b (x k) i) atTop
      (𝓝 (systemResidual A b xStar i)) := (residual_continuous A b i).tendsto xStar |>.comp hconv
  have hxStar (i : Fin n) : 0 ≤ xStar i :=
    ge_of_tendsto (hxi i) (Eventually.of_forall (fun k => (hfeas k).1 i))
  have hFStar (i : Fin n) : 0 ≤ systemResidual A b xStar i :=
    ge_of_tendsto (hFi i) (Eventually.of_forall (fun k => (hfeas k).2 i))
  by_contra hnot
  have hsome : ∃ i, 0 < systemResidual A b xStar i := by
    by_contra h
    apply hnot
    funext i
    exact le_antisymm (le_of_not_gt (fun hi => h ⟨i, hi⟩)) (hFStar i)
  obtain ⟨a, ha⟩ := hsome
  have haev : ∀ᶠ k in atTop, 0 < systemResidual A b (x k) a :=
    (hFi a).eventually (Ioi_mem_nhds ha)
  have hsel : ∀ᶠ k in atTop, ∃ j : Fin n,
      (∀ i, systemResidual A b (x k) i ≤ systemResidual A b (x k) j) ∧
      ∃ p : ℕ,
        IsLeast {r : ℕ | 0 ≤ systemResidual A b (coordinateTrial (x k) j (delta₁ ^ r)) j} p ∧
        x (k + 1) j = (1 - delta₁ ^ p) * x k j := by
    apply haev.mono
    intro k hak
    rcases hx.2.2 k with ⟨hzero, _⟩ | ⟨_, j, p, q, hj, hp, _, hyj, _⟩
    · have hz : systemResidual A b (x k) a = 0 := congrFun hzero a
      exact (not_lt_of_ge hz.le hak).elim
    · exact ⟨j, hj, p, hp, hyj⟩
  obtain ⟨i, hi⟩ := Filter.frequently_exists.mp hsel.frequently
  have hmax : systemResidual A b xStar a ≤ systemResidual A b xStar i :=
    le_of_tendsto_of_tendsto_of_frequently (hFi a) (hFi i)
      (hi.mono (fun _ hk => hk.1 a))
  have hpos : 0 < systemResidual A b xStar i := ha.trans_le hmax
  have hmpos : 0 < m - 1 := Nat.sub_pos_of_lt (lt_trans Nat.one_lt_two hm)
  have hxpos : 0 < xStar i := coordinate_pos hmpos (hZ) hb hxStar hpos
  obtain ⟨pStar, hpStar⟩ := small_trial_accepted A b xStar i hpos hd₁
  have htrial : Tendsto (fun k => systemResidual A b (coordinateTrial (x k) i (delta₁ ^ pStar)) i)
      atTop (𝓝 (systemResidual A b (coordinateTrial xStar i (delta₁ ^ pStar)) i)) :=
    ((residual_continuous A b i).comp (coordinateTrial_continuous i (delta₁ ^ pStar))).tendsto
      xStar |>.comp hconv
  have htrialev : ∀ᶠ k in atTop,
      0 < systemResidual A b (coordinateTrial (x k) i (delta₁ ^ pStar)) i :=
    htrial.eventually (Ioi_mem_nhds hpStar)
  have hdecrease : ∃ᶠ k in atTop,
      x (k + 1) i ≤ (1 - delta₁ ^ pStar) * x k i := by
    apply (hi.and_eventually htrialev).mono
    intro k hk
    obtain ⟨p, hp, heq⟩ := hk.1.2
    have hple : p ≤ pStar := hp.2 hk.2.le
    have hpow : delta₁ ^ pStar ≤ delta₁ ^ p :=
      pow_le_pow_of_le_one hd₁.1.le hd₁.2.le hple
    rw [heq]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left hpow 1) ((hfeas k).1 i)
  have hxnext : Tendsto (fun k => x (k + 1) i) atTop (𝓝 (xStar i)) :=
    (hxi i).comp (tendsto_add_atTop_nat 1)
  have hcontr : xStar i ≤ (1 - delta₁ ^ pStar) * xStar i :=
    le_of_tendsto_of_tendsto_of_frequently hxnext
      ((hxi i).const_mul (1 - delta₁ ^ pStar)) hdecrease
  have hstrict : 0 < delta₁ ^ pStar * xStar i := mul_pos (pow_pos hd₁.1 pStar) hxpos
  have hless : (1 - delta₁ ^ pStar) * xStar i < xStar i := by
    rw [sub_mul, one_mul]
    exact sub_lt_self _ hstrict
  exact (not_lt_of_ge hcontr) hless


/-- **Theorem 3.2** (Bai, He, Ling, Zhou), source-faithful form. Let `m > 2`, let `A` be a
nonsingular M-tensor, `b ≥ 0` and `δ₁, δ₂ ∈ (0, 1)`. If `x*` is the limit of a sequence
generated by Algorithm 1, then `x*` solves `F(x) = A x^{m-1} - b = 0`. -/
theorem systemResidual_eq_zero_of_tendsto {m n : ℕ} (hm : 2 < m)
    (A : Tensor m n) (b : Fin n → ℝ) (hA : IsNonsingularMTensor A)
    (hb : ∀ i, 0 ≤ b i) (delta₁ delta₂ : ℝ)
    (hd₁ : 0 < delta₁ ∧ delta₁ < 1) (hd₂ : 0 < delta₂ ∧ delta₂ < 1)
    (x : ℕ → Fin n → ℝ) (hx : GeneratedSequence A b delta₁ delta₂ x)
    (xStar : Fin n → ℝ) (hlim : Tendsto x atTop (𝓝 xStar)) :
    systemResidual A b xStar = 0 :=
  systemResidual_eq_zero_of_mapClusterPt_of_isZTensor hm A b hA.isZTensor hb delta₁ delta₂ hd₁ hd₂ x
    hx xStar hlim.mapClusterPt

/-- For `m > 2`, a nonsingular M-tensor `A`, `b ≥ 0`, and both step parameters in `(0, 1)`,
every sequence generated by Algorithm 1 converges (the convergence part of Theorem 3.1),
and its limit `xStar` solves `F(xStar) = 0` (Theorem 3.2). -/
theorem exists_tendsto_systemResidual_eq_zero {m n : ℕ} (hm : 2 < m)
    (A : Tensor m n) (b : Fin n → ℝ) (hA : IsNonsingularMTensor A)
    (hb : ∀ i, 0 ≤ b i) (delta₁ delta₂ : ℝ)
    (hd₁ : 0 < delta₁ ∧ delta₁ < 1) (hd₂ : 0 < delta₂ ∧ delta₂ < 1)
    (x : ℕ → Fin n → ℝ) (hx : GeneratedSequence A b delta₁ delta₂ x) :
    ∃ xStar : Fin n → ℝ, Tendsto x atTop (𝓝 xStar) ∧ systemResidual A b xStar = 0 := by
  obtain ⟨xStar, hlim⟩ := sequence_converges hm hA.isZTensor hb hd₁ hd₂ hx
  exact ⟨xStar, hlim,
    systemResidual_eq_zero_of_tendsto hm A b hA hb delta₁ delta₂ hd₁ hd₂ x hx xStar hlim⟩

end MultilinearSystem
