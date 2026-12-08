/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Linarith

/-!
# Semidefinite relaxation for steady-state data consistency

The lifted state `xOf` and first basis vector `e1`, the measurement matrix `measMatrix`,
the steady-state predicate `IsSteady` and data-bounds predicate `DataBounds`, the
semidefinite relaxation `RelaxFeasible` and its dual `DualFeasible`, and the main result
`semidefiniteRelaxation_dataConsistency`: the feasible set of the relaxation is convex and
contains the lifting of every consistent steady state, every feasible rank-one point
projects to a steady state consistent with the data, and for zero objective any dual
feasible point with positive value certifies infeasibility of both the relaxation and the
original problem.

Source: L. Kuepfer, U. Sauer, P. A. Parrilo, "Efficient classification of complete
parameter regions based on semidefinite programming", BMC Bioinformatics 8 (2007) 12,
Equations 1 to 8, 16 and 17 (convex relaxation) and 18 to 20 (weak duality),
https://doi.org/10.1186/1471-2105-8-12.
-/

@[expose] public section

namespace WantedExt.Biology.SteadyStateDataConsistencyWanted

/-- The lifted state `x = (1, y)`. -/
noncomputable def xOf (n : ℕ) (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Matrix.vecCons 1 y

/-- The first basis vector `e₁` of `ℝⁿ⁺¹`. -/
noncomputable def e1 (n : ℕ) : Fin (n + 1) → ℝ :=
  fun i => if i = 0 then 1 else 0

/-- The measurement matrix: for each measurement `j`, one row for the upper data bound
and one for the lower data bound, prepending `∓(1 ∓ ε) bⱼ` to a row of `±M`. -/
noncomputable def measMatrix (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (ε : ℝ) : Matrix (Fin m × Bool) (Fin (n + 1)) ℝ :=
  fun r => match r with
    | (j, false) => Matrix.vecCons ((1 + ε) * b j) (fun k => -(M j k))
    | (j, true) => Matrix.vecCons (-((1 - ε) * b j)) (fun k => M j k)

/-- The quadratic steady-state equations `xᵀ Qᵢ x = 0` at `x = (1, y)`. -/
def IsSteady (n : ℕ)
    (Q : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (y : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, dotProduct (xOf n y) ((Q i).mulVec (xOf n y)) = 0

/-- The measured totals with relative accuracy: `(1 - ε) b ≤ M y ≤ (1 + ε) b`. -/
def DataBounds (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (ε : ℝ) (y : Fin n → ℝ) : Prop :=
  ∀ j : Fin m, (1 - ε) * b j ≤ (M.mulVec y) j ∧ (M.mulVec y) j ≤ (1 + ε) * b j

/-- The semidefinite relaxation: `Tr (Qᵢ X) = 0`, `X₀₀ = 1`, `L X e₁ ≥ 0`,
`L X Lᵀ ≥ 0` entrywise, and `X ⪰ 0`. -/
def RelaxFeasible (m n : ℕ)
    (Q : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (L : Matrix (Fin m × Bool) (Fin (n + 1)) ℝ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  (∀ i : Fin n, Matrix.trace ((Q i) * X) = 0) ∧
    X 0 0 = 1 ∧
    (∀ r : Fin m × Bool, 0 ≤ (L.mulVec (X.mulVec (e1 n))) r) ∧
    (∀ r s : Fin m × Bool, 0 ≤ ((L * X * Matrix.transpose L) r s)) ∧
    X.PosSemidef

/-- **Dual feasibility for the relaxation** at objective `Qobj`: for multipliers `γ`, `λᵢ`,
`r` and `S`, the matrix `Qobj − (γ e₁ e₁ᵀ + Σᵢ λᵢ Qᵢ + e₁ (Lᵀ r)ᵀ + (Lᵀ r) e₁ᵀ + Lᵀ S L)` is
positive semidefinite, with `r ≥ 0` and `S ≥ 0` entrywise and `S` zero on the diagonal. -/
def DualFeasible (m n : ℕ)
    (Qobj : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (Q : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (L : Matrix (Fin m × Bool) (Fin (n + 1)) ℝ)
    (γ : ℝ) (lam : Fin n → ℝ) (r : Fin m × Bool → ℝ)
    (S : Matrix (Fin m × Bool) (Fin m × Bool) ℝ) : Prop :=
  (Qobj - (γ • Matrix.vecMulVec (e1 n) (e1 n) +
    (∑ i, lam i • Q i) +
    Matrix.vecMulVec (e1 n) ((Matrix.transpose L).mulVec r) +
    Matrix.vecMulVec ((Matrix.transpose L).mulVec r) (e1 n) +
    Matrix.transpose L * S * L)).PosSemidef ∧
    (∀ a : Fin m × Bool, 0 ≤ r a) ∧
    (∀ a b : Fin m × Bool, 0 ≤ S a b) ∧
    (∀ a : Fin m × Bool, S a a = 0)

private theorem e1_dotProduct (n : ℕ) (w : Fin (n + 1) → ℝ) :
    (e1 n) ⬝ᵥ w = w 0 := by
  simp only [dotProduct, e1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private theorem vecMul_e1 (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (j : Fin (n + 1)) : Matrix.vecMul (e1 n) X j = X 0 j := by
  simp only [Matrix.vecMul, dotProduct, e1, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem mulVec_e1 (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) : (X.mulVec (e1 n)) i = X i 0 := by
  simp only [Matrix.mulVec, dotProduct, e1, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem vecCons_dotProduct_tail (n : ℕ) (a : ℝ) (v : Fin n → ℝ)
    (x : Fin (n + 1) → ℝ) (hx0 : x 0 = 1) :
    (Matrix.vecCons a v) ⬝ᵥ x = a + v ⬝ᵥ (fun i => x i.succ) := by
  simp only [dotProduct, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [hx0, mul_one]

private theorem measRow_false (n m : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (ε : ℝ) (x : Fin (n + 1) → ℝ) (hx0 : x 0 = 1) (j : Fin m) :
    ((measMatrix m n M b ε).mulVec x) (j, false)
      = (1 + ε) * b j - (M.mulVec (fun i => x i.succ)) j := by
  change (Matrix.vecCons ((1 + ε) * b j) (fun k => -(M j k))) ⬝ᵥ x
    = (1 + ε) * b j - (M.mulVec (fun i => x i.succ)) j
  rw [vecCons_dotProduct_tail _ _ _ _ hx0]
  have hsum : (fun k => -(M j k)) ⬝ᵥ (fun i => x i.succ)
      = -((M.mulVec (fun i => x i.succ)) j) := by
    simp only [dotProduct, Matrix.mulVec, ← Finset.sum_neg_distrib, neg_mul]
  rw [hsum, sub_eq_add_neg]

private theorem measRow_true (n m : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (ε : ℝ) (x : Fin (n + 1) → ℝ) (hx0 : x 0 = 1) (j : Fin m) :
    ((measMatrix m n M b ε).mulVec x) (j, true)
      = (M.mulVec (fun i => x i.succ)) j - (1 - ε) * b j := by
  change (Matrix.vecCons (-((1 - ε) * b j)) (fun k => M j k)) ⬝ᵥ x
    = (M.mulVec (fun i => x i.succ)) j - (1 - ε) * b j
  rw [vecCons_dotProduct_tail _ _ _ _ hx0]
  have hsum : (fun k => M j k) ⬝ᵥ (fun i => x i.succ)
      = (M.mulVec (fun i => x i.succ)) j := by
    simp only [dotProduct, Matrix.mulVec]
  rw [hsum]
  abel

private theorem trace_mul_vecMulVec_self (n : ℕ)
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ)
    (hQ : Q.IsSymm) : (Q * Matrix.vecMulVec x x).trace = x ⬝ᵥ (Q.mulVec x) := by
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_vecMulVec, hQ,
    Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
  have hQx : Matrix.vecMul x Q = Q.mulVec x := by
    have h := (Matrix.mulVec_transpose Q x).symm
    rwa [hQ] at h
  rw [hQx]

private theorem vecMulVec_self_mulVec_e1 (n : ℕ) (x : Fin (n + 1) → ℝ)
    (hx0 : x 0 = 1) : (Matrix.vecMulVec x x).mulVec (e1 n) = x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, e1, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hx0, mul_one]

private theorem measLXL_entry (n m : ℕ)
    (L : Matrix (Fin m × Bool) (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ)
    (r s : Fin m × Bool) :
    ((L * Matrix.vecMulVec x x * Matrix.transpose L) r s)
      = (L.mulVec x) r * (L.mulVec x) s := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose,
    Matrix.vecMulVec_apply]

private theorem trace_nonneg_of_entrywise {ι : Type*} [Fintype ι]
    (S Y : Matrix ι ι ℝ) (hS : ∀ a b, 0 ≤ S a b) (hY : ∀ a b, 0 ≤ Y a b) :
    0 ≤ (S * Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (hS i k) (hY k i)

private theorem dotProduct_nonneg_of_nonneg {ι : Type*} [Fintype ι]
    (r u : ι → ℝ) (hr : ∀ a, 0 ≤ r a) (hu : ∀ a, 0 ≤ u a) : 0 ≤ r ⬝ᵥ u := by
  simp only [dotProduct]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hr a) (hu a)

private theorem w_dotProduct_eq (n m : ℕ)
    (L : Matrix (Fin m × Bool) (Fin (n + 1)) ℝ) (r : Fin m × Bool → ℝ)
    (v : Fin (n + 1) → ℝ) :
    ((Matrix.transpose L).mulVec r) ⬝ᵥ v = r ⬝ᵥ (L.mulVec v) := by
  rw [dotProduct_comm]
  exact Matrix.dotProduct_transpose_mulVec L v r

private theorem psd_trace_mul_nonneg {ι : Type*} [Fintype ι]
    (Z X : Matrix ι ι ℝ) (hZ : Z.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (Z * X).trace := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hZ
  rw [Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_nonneg
  intro k _
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
  have hsymm : X.IsSymm := hX.isHermitian.isSymm
  have hvecMul : Matrix.vecMul (star (v k)) X = X.mulVec (v k) := by
    rw [star_trivial]
    ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.mulVec]
    apply Finset.sum_congr rfl
    intro i _
    rw [hsymm.apply i j, mul_comm]
  rw [hvecMul]
  have h := hX.dotProduct_mulVec_nonneg (v k)
  rwa [star_trivial] at h

private theorem trace_vecMulVec_e1 (n : ℕ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ((Matrix.vecMulVec (e1 n) (e1 n)) * X).trace = X 0 0 := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, e1_dotProduct, vecMul_e1]

private theorem gamma_term (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (γ : ℝ) : ((γ • Matrix.vecMulVec (e1 n) (e1 n)) * X).trace = γ * X 0 0 := by
  rw [Matrix.smul_mul, Matrix.trace_smul, trace_vecMulVec_e1, smul_eq_mul]

private theorem sigma_term_zero (n : ℕ)
    (Q : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (lam : Fin n → ℝ)
    (htr : ∀ i, ((Q i) * X).trace = 0) :
    (((∑ i, lam i • Q i)) * X).trace = 0 := by
  rw [Finset.sum_mul, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Matrix.smul_mul, Matrix.trace_smul, htr i, smul_zero]

private theorem trace_e1w (n : ℕ) (w : Fin (n + 1) → ℝ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ((Matrix.vecMulVec (e1 n) w) * X).trace = w ⬝ᵥ (X.mulVec (e1 n)) := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, e1_dotProduct]
  simp only [Matrix.vecMul, dotProduct, mulVec_e1]

private theorem trace_we1 (n : ℕ) (w : Fin (n + 1) → ℝ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hX : X.IsSymm) :
    ((Matrix.vecMulVec w (e1 n)) * X).trace = w ⬝ᵥ (X.mulVec (e1 n)) := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
  have hfun : Matrix.vecMul (e1 n) X = X.mulVec (e1 n) := by
    ext j
    rw [vecMul_e1, mulVec_e1]
    exact (hX.apply 0 j).symm
  rw [hfun]

private theorem trace_LSL_cycle (n m : ℕ)
    (L : Matrix (Fin m × Bool) (Fin (n + 1)) ℝ)
    (S : Matrix (Fin m × Bool) (Fin m × Bool) ℝ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ((Matrix.transpose L * S * L) * X).trace
      = (S * (L * X * Matrix.transpose L)).trace := by
  have h1 : (Matrix.transpose L * S * L) * X
      = (Matrix.transpose L * S) * (L * X) := Matrix.mul_assoc _ _ _
  have h2 : (L * X) * (Matrix.transpose L * S)
      = L * X * Matrix.transpose L * S := (Matrix.mul_assoc _ _ _).symm
  rw [h1, Matrix.trace_mul_comm, h2, Matrix.trace_mul_comm]

private theorem convex_relaxFeasible (n m : ℕ)
    (Q : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (L : Matrix (Fin m × Bool) (Fin (n + 1)) ℝ) :
    Convex ℝ {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ |
      RelaxFeasible m n Q L X} := by
  intro X hX Y hY a b ha hb hab
  simp only [RelaxFeasible, Set.mem_ofPred_eq] at hX hY ⊢
  obtain ⟨hXtr, hX00, hXle1, hXll, hXpsd⟩ := hX
  obtain ⟨hYtr, hY00, hYle1, hYll, hYpsd⟩ := hY
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hXtr i, hYtr i,
      mul_zero, mul_zero, add_zero]
  · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      hX00, hY00]
    linarith
  · intro r
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hXle1 r)) (mul_nonneg hb (hYle1 r))
  · intro r s
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hXll r s)) (mul_nonneg hb (hYll r s))
  · exact Matrix.PosSemidef.add (hXpsd.smul ha) (hYpsd.smul hb)

private theorem lift_relaxFeasible (n m : ℕ)
    (Q : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hQ : ∀ i, (Q i).IsSymm)
    (M : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ε : ℝ)
    (y : Fin n → ℝ) (hs : IsSteady n Q y) (hd : DataBounds m n M b ε y) :
    RelaxFeasible m n Q (measMatrix m n M b ε)
      (Matrix.vecMulVec (xOf n y) (xOf n y)) := by
  have hx0 : (xOf n y) 0 = 1 := Matrix.cons_val_zero 1 y
  have htail : (fun i : Fin n => (xOf n y) i.succ) = y :=
    funext fun i => Matrix.cons_val_succ 1 y i
  have hXe1 : (Matrix.vecMulVec (xOf n y) (xOf n y)).mulVec (e1 n) = xOf n y :=
    vecMulVec_self_mulVec_e1 n (xOf n y) hx0
  have hrow : ∀ r, 0 ≤ ((measMatrix m n M b ε).mulVec (xOf n y)) r := by
    rintro ⟨j, c⟩
    cases c
    · have hrow0 := measRow_false n m M b ε (xOf n y) hx0 j
      rw [hrow0, htail]
      have hle := (hd j).2
      linarith
    · have hrow1 := measRow_true n m M b ε (xOf n y) hx0 j
      rw [hrow1, htail]
      have hle := (hd j).1
      linarith
  simp only [RelaxFeasible]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [trace_mul_vecMulVec_self _ _ _ (hQ i)]
    exact hs i
  · simp [Matrix.vecMulVec_apply, xOf, Matrix.cons_val_zero]
  · intro r
    rw [hXe1]
    exact hrow r
  · intro r s
    rw [measLXL_entry n m _ _ r s]
    exact mul_nonneg (hrow r) (hrow s)
  · have h := Matrix.posSemidef_vecMulVec_self_star (xOf n y)
    rwa [star_trivial] at h

private theorem rankone_projection (n m : ℕ)
    (Q : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hQ : ∀ i, (Q i).IsSymm)
    (M : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ε : ℝ)
    (x : Fin (n + 1) → ℝ)
    (h : RelaxFeasible m n Q (measMatrix m n M b ε) (Matrix.vecMulVec x x))
    (hx0 : x 0 = 1) :
    IsSteady n Q (fun i => x i.succ) ∧ DataBounds m n M b ε (fun i => x i.succ) := by
  simp only [RelaxFeasible, IsSteady, DataBounds] at h ⊢
  obtain ⟨htr, _, hLXe1, _, _⟩ := h
  have hxOf : xOf n (fun i => x i.succ) = x := by
    unfold xOf
    rw [← hx0]
    exact Matrix.cons_head_tail x
  have hXe1 : (Matrix.vecMulVec x x).mulVec (e1 n) = x :=
    vecMulVec_self_mulVec_e1 n x hx0
  have hrow : ∀ r, 0 ≤ ((measMatrix m n M b ε).mulVec x) r := by
    intro r
    have hr := hLXe1 r
    rwa [hXe1] at hr
  refine ⟨?_, ?_⟩
  · intro i
    rw [hxOf, ← trace_mul_vecMulVec_self _ _ _ (hQ i)]
    exact htr i
  · intro j
    have hlo := hrow (j, true)
    have hhi := hrow (j, false)
    have erow0 := measRow_true n m M b ε x hx0 j
    have erow1 := measRow_false n m M b ε x hx0 j
    rw [erow0] at hlo
    rw [erow1] at hhi
    exact ⟨by linarith, by linarith⟩

private theorem dual_certifies_infeasible (n m : ℕ)
    (Q : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (L : Matrix (Fin m × Bool) (Fin (n + 1)) ℝ)
    (γ : ℝ) (lam : Fin n → ℝ) (r : Fin m × Bool → ℝ)
    (S : Matrix (Fin m × Bool) (Fin m × Bool) ℝ)
    (hd : DualFeasible m n 0 Q L γ lam r S) (hγ : 0 < γ) :
    ¬∃ X, RelaxFeasible m n Q L X := by
  simp only [DualFeasible] at hd
  obtain ⟨hZ, hr, hS, _⟩ := hd
  rintro ⟨X, hX⟩
  simp only [RelaxFeasible] at hX
  obtain ⟨htr, h00, hLXe1, hLXL, hXpsd⟩ := hX
  have hXsymm : X.IsSymm := hXpsd.isHermitian.isSymm
  have hQobj : (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      = (0 - (γ • Matrix.vecMulVec (e1 n) (e1 n) + (∑ i, lam i • Q i)
        + Matrix.vecMulVec (e1 n) ((Matrix.transpose L).mulVec r)
        + Matrix.vecMulVec ((Matrix.transpose L).mulVec r) (e1 n)
        + Matrix.transpose L * S * L))
        + (γ • Matrix.vecMulVec (e1 n) (e1 n) + (∑ i, lam i • Q i)
        + Matrix.vecMulVec (e1 n) ((Matrix.transpose L).mulVec r)
        + Matrix.vecMulVec ((Matrix.transpose L).mulVec r) (e1 n)
        + Matrix.transpose L * S * L) := (sub_add_cancel _ _).symm
  have hcombine : ((0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * X).trace
      = (((0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        - (γ • Matrix.vecMulVec (e1 n) (e1 n) + (∑ i, lam i • Q i)
        + Matrix.vecMulVec (e1 n) ((Matrix.transpose L).mulVec r)
        + Matrix.vecMulVec ((Matrix.transpose L).mulVec r) (e1 n)
        + Matrix.transpose L * S * L)) * X).trace
      + (((γ • Matrix.vecMulVec (e1 n) (e1 n))) * X).trace
      + ((((∑ i, lam i • Q i))) * X).trace
      + ((Matrix.vecMulVec (e1 n) ((Matrix.transpose L).mulVec r)) * X).trace
      + ((Matrix.vecMulVec ((Matrix.transpose L).mulVec r) (e1 n)) * X).trace
      + ((Matrix.transpose L * S * L) * X).trace := by
    conv_lhs => rw [hQobj]
    simp only [Matrix.add_mul, Matrix.trace_add]
    ac_rfl
  have hE := gamma_term n X γ
  have hSig := sigma_term_zero n Q X lam htr
  have he1w := trace_e1w n ((Matrix.transpose L).mulVec r) X
  have hwe1 := trace_we1 n ((Matrix.transpose L).mulVec r) X hXsymm
  have hSl : 0 ≤ ((Matrix.transpose L * S * L) * X).trace := by
    rw [trace_LSL_cycle]
    exact trace_nonneg_of_entrywise _ _ hS hLXL
  have hZX : 0 ≤ (((0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      - (γ • Matrix.vecMulVec (e1 n) (e1 n) + (∑ i, lam i • Q i)
      + Matrix.vecMulVec (e1 n) ((Matrix.transpose L).mulVec r)
      + Matrix.vecMulVec ((Matrix.transpose L).mulVec r) (e1 n)
      + Matrix.transpose L * S * L)) * X).trace :=
    psd_trace_mul_nonneg _ _ hZ hXpsd
  have hW : 0 ≤ ((Matrix.transpose L).mulVec r) ⬝ᵥ (X.mulVec (e1 n)) := by
    rw [w_dotProduct_eq]
    exact dotProduct_nonneg_of_nonneg _ _ hr hLXe1
  have hQ0 : ((0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * X).trace = 0 := by
    rw [Matrix.zero_mul, Matrix.trace_zero]
  rw [hQ0, hE, hSig, he1w, hwe1, h00] at hcombine
  linarith only [hcombine, hZX, hW, hSl, hγ]

/-- **Semidefinite relaxation for steady-state data consistency** (Kuepfer–Sauer–Parrilo
2007, Equations 1 to 8 and 16 to 20). For a mass-action model whose
steady-state equations are quadratic in the concentrations `y`, written `xᵀ Qᵢ x = 0`
with `x = (1, y)` and symmetric `Qᵢ`, and measured totals `M y = b` imposed with relative
accuracy `ε`, the lifting `X = x xᵀ` with `Tr (Qᵢ X) = 0`, `X₀₀ = 1`, `L X e₁ ≥ 0`,
`L X Lᵀ ≥ 0` entrywise and `X ⪰ 0` is a convex relaxation: its feasible set is convex and contains
the lifting of every consistent steady state; every feasible rank-one point `X = x xᵀ`
with `x₀ = 1` projects to a steady state consistent with the data; and for zero
objective, any dual feasible point with positive value certifies that both the relaxation
and the original problem are infeasible. Indices are zero-based (`X 0 0 = 1` renders
`X₁₁ = 1`); each measurement gives two rows of `L` (upper and lower bound); rank one is
rendered as the explicit factorization. The matrices `Qᵢ` encode the rate constants of
the source (affine in `k`), so inconsistency of `k` is rendered as infeasibility of the
original problem for the given `Q`.

Source: L. Kuepfer, U. Sauer, P. A. Parrilo, "Efficient classification of complete
parameter regions based on semidefinite programming", BMC Bioinformatics 8 (2007) 12,
Equations 1 to 8, 16 and 17 (convex relaxation) and 18 to 20 (weak duality),
https://doi.org/10.1186/1471-2105-8-12. -/
public theorem semidefiniteRelaxation_dataConsistency
    (n m : ℕ)
    (Q : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hQ : ∀ i, (Q i).IsSymm)
    (M : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ε : ℝ) :
    let L := measMatrix m n M b ε
    (Convex ℝ {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ |
        RelaxFeasible m n Q L X} ∧
      ∀ y : Fin n → ℝ, IsSteady n Q y → DataBounds m n M b ε y →
        RelaxFeasible m n Q L (Matrix.vecMulVec (xOf n y) (xOf n y))) ∧
    (∀ x : Fin (n + 1) → ℝ,
      RelaxFeasible m n Q L (Matrix.vecMulVec x x) → x 0 = 1 →
        IsSteady n Q (fun i : Fin n => x i.succ) ∧
          DataBounds m n M b ε (fun i : Fin n => x i.succ)) ∧
    ∀ γ : ℝ, ∀ lam : Fin n → ℝ, ∀ r : Fin m × Bool → ℝ,
      ∀ S : Matrix (Fin m × Bool) (Fin m × Bool) ℝ,
        DualFeasible m n (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) Q L γ lam r S →
          0 < γ →
            ¬ (∃ X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
              RelaxFeasible m n Q L X) ∧
            ¬ (∃ y : Fin n → ℝ, IsSteady n Q y ∧ DataBounds m n M b ε y)
    := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact convex_relaxFeasible n m Q _
  · intro y hs hd
    exact lift_relaxFeasible n m Q hQ M b ε y hs hd
  · intro x hx hx0
    exact rankone_projection n m Q hQ M b ε x hx hx0
  · intro γ lam r S hdual hγ
    have hnoX := dual_certifies_infeasible n m Q _ γ lam r S hdual hγ
    refine ⟨hnoX, ?_⟩
    rintro ⟨y, hs, hd'⟩
    exact hnoX ⟨Matrix.vecMulVec (xOf n y) (xOf n y),
      lift_relaxFeasible n m Q hQ M b ε y hs hd'⟩

end WantedExt.Biology.SteadyStateDataConsistencyWanted
