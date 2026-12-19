/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wahba's loss for paired observations of directions

## i. Overview

A matrix acts on the reference-frame vector, so the residual is measured in body coordinates.
The loss is defined even for a non-orthogonal matrix; the trace formula needs orthogonality,
whereas an optimal attitude is sought only among proper rotations. The weights need not sum to one.

## ii. Key results

The loss vanishes precisely when every positive-weight observation is fitted. On orthogonal
matrices it is the sum of the weights minus the trace against the transposed attitude profile.

## iii. Table of contents

* Observation data, the loss function and the optimality predicate.
* Nonnegativity, the zero-loss criterion and rescaling of the weights.
* The attitude profile matrix and the trace formula.

## iv. References

* G. Wahba, [A least squares estimate of satellite attitude](https://doi.org/10.1137/1007077),
  *SIAM Review* 7 (1965), 409, Problem 65-1.
* F. L. Markley, [Statistical Attitude Determination](https://ntrs.nasa.gov/citations/20180000027),
  “Single Frame Methods”, Eqs. (1)–(5).
* F. L. Markley, *Attitude Determination Using Two Vector Measurements*,
  [NASA tutorial](https://ntrs.nasa.gov/citations/19990052720), Introduction and
  “The Optimal Solution”, Eqs. (15)–(17).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped RealInnerProductSpace

namespace WantedExt.Physics

/-- A nonempty finite list of pairs of unit body-frame and reference-frame vectors in $ℝ^3$,
with one nonnegative real weight per pair. The two vectors are measurements or predictions of
one direction, not necessarily exactly related by a single rotation.

Sources: Markley, *Statistical Attitude Determination*, “Wahba's Problem”, Eqs. (1)–(2). -/
structure WahbaData where
  /-- Number of paired observations.

Sources: Markley, *Attitude Determination Using Two Vector Measurements*, Eq. (15). -/
  n : ℕ
  /-- The observation list contains at least one pair.

Sources: The nonempty-list convention for Markley's loss, Eq. (15). -/
  hn : 1 ≤ n
  /-- Body-frame components of the measured direction for each observation.

Sources: Markley, *Statistical Attitude Determination*, Eq. (1). -/
  b : Fin n → EuclideanSpace ℝ (Fin 3)
  /-- Reference-frame components of the corresponding direction for each observation.

Sources: Markley, *Statistical Attitude Determination*, Eq. (1). -/
  r : Fin n → EuclideanSpace ℝ (Fin 3)
  /-- Every body-frame direction has Euclidean norm one.

Sources: Markley, *Statistical Attitude Determination*, Eq. (1). -/
  hb : ∀ i, ‖b i‖ = 1
  /-- Every reference-frame direction has Euclidean norm one.

Sources: Markley, *Statistical Attitude Determination*, Eq. (1). -/
  hr : ∀ i, ‖r i‖ = 1
  /-- Real weight of each paired observation.

Sources: Markley, *Statistical Attitude Determination*, Eq. (1). -/
  a : Fin n → ℝ
  /-- Each observation has nonnegative weight, including the possibility of zero.

Sources: Markley, *Statistical Attitude Determination*, Eq. (1). -/
  ha : ∀ i, 0 ≤ a i

/-- For a nonempty list of unit direction pairs with nonnegative weights and any real $3×3$
matrix $A$, the loss is $L(A)=\tfrac12\sum_i a_i\lVert b_i-Ar_i\rVert_2^2$.

Sources: Markley, *Statistical Attitude Determination*, Eq. (1); Wahba, Problem 65-1. -/
def WahbaData.loss (data : WahbaData) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  1 / 2 * ∑ i, data.a i * ‖data.b i - WithLp.toLp 2 (A *ᵥ data.r i)‖ ^ 2

/-- For nonempty unit direction pairs with nonnegative weights, the type of functions on real
$3×3$ matrices satisfying $L(A)=\tfrac12\sum_i a_i\lVert b_i-Ar_i\rVert_2^2$ for every $A$.

Sources: Markley, *Statistical Attitude Determination*, Eq. (1). -/
def WahbaData.LossFunction (data : WahbaData) : Type :=
  { L : Matrix (Fin 3) (Fin 3) ℝ → ℝ // ∀ A, L A = data.loss A }

/-- For nonempty unit direction pairs with nonnegative weights, this loss on all real $3×3$
matrices is $L(A)=\tfrac12\sum_i a_i\lVert b_i-Ar_i\rVert_2^2$, with the Euclidean norm and
$A$ acting from reference-frame to body-frame coordinates.

Sources: G. Wahba, *A least squares estimate of satellite attitude* (1965), Problem 65-1;
F. L. Markley, *Statistical Attitude Determination*, Eq. (1), and *Attitude Determination Using
Two Vector Measurements*, Introduction and Eq. (15). -/
def wahba_loss_function (data : WahbaData) : data.LossFunction :=
  ⟨data.loss, fun _ => rfl⟩

/-- For nonempty unit direction pairs, nonnegative weights and a loss satisfying Wahba's formula,
a real $3×3$ matrix is optimal when it lies in $SO(3)$ and attains the minimum loss on $SO(3)$.

Sources: Wahba, Problem 65-1; Markley, *Attitude Determination Using Two Vector Measurements*,
Introduction and Eq. (15). -/
def WahbaData.IsOptimalAttitudeMatrix (data : WahbaData) (L : data.LossFunction)
    (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
    IsMinOn L.val (Matrix.specialOrthogonalGroup (Fin 3) ℝ) A

namespace WahbaData

/-- For nonempty unit direction pairs with nonnegative weights, the loss is nonnegative at every
real $3×3$ matrix, whether or not it is orthogonal.

Sources: Derived here from Markley, *Statistical Attitude Determination*, Eq. (1). -/
lemma loss_nonneg (data : WahbaData) (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ data.loss A :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_nonneg (data.ha i) (sq_nonneg _))

/-- For nonempty unit direction pairs with nonnegative weights and any real $3×3$ matrix $A$,
$L(A)=0$ iff $b_i=Ar_i$ for every observation of strictly positive weight.

Sources: Derived here from Markley, *Statistical Attitude Determination*, Eqs. (1)–(2). -/
lemma loss_eq_zero_iff (data : WahbaData) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    data.loss A = 0 ↔ ∀ i, 0 < data.a i → data.b i = WithLp.toLp 2 (A *ᵥ data.r i) := by
  rw [loss, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (data.ha i) (sq_nonneg _))]
  constructor
  · intro h i hi
    apply sub_eq_zero.mp
    simpa using (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left hi.ne'
  · intro h i _
    rcases (data.ha i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
    · simp [h i hi]

/-- For nonempty unit direction pairs with nonnegative weights and a nonnegative real $c$,
replace each weight $a_i$ by $c a_i$, leaving both direction vectors unchanged.

Sources: Markley, *Statistical Attitude Determination*, discussion following Eq. (1);
the zero scale is included here. -/
def scaleWeights (data : WahbaData) (c : ℝ) (hc : 0 ≤ c) : WahbaData :=
  { data with a := fun i => c * data.a i, ha := fun i => mul_nonneg hc (data.ha i) }

/-- For nonempty unit direction pairs with nonnegative weights, multiplying every weight by a
nonnegative real $c$ multiplies the loss at each real $3×3$ matrix by $c$.

Sources: Derived here from Markley, *Statistical Attitude Determination*, Eq. (1). -/
lemma loss_scaleWeights (data : WahbaData) (c : ℝ) (hc : 0 ≤ c) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (data.scaleWeights c hc).loss A = c * data.loss A := by
  let e (i : Fin data.n) := ‖data.b i - WithLp.toLp 2 (A *ᵥ data.r i)‖ ^ 2
  change 1 / 2 * (∑ i, (c * data.a i) * e i) = c * (1 / 2 * ∑ i, data.a i * e i)
  simp only [mul_assoc c, ← Finset.mul_sum]
  exact mul_left_comm _ _ _

/-- For nonempty unit direction pairs with nonnegative weights, the attitude profile matrix is
$B=\sum_i a_i b_i r_i^T$, with body components indexing rows and reference components columns.

Sources: Markley, *Statistical Attitude Determination*, Eq. (5), and *Attitude Determination
Using Two Vector Measurements*, Eq. (17). -/
def attitudeProfile (data : WahbaData) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ i, data.a i • Matrix.vecMulVec (data.b i) (data.r i)

private lemma norm_sq_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [← Matrix.dotProduct_transpose_mulVec A, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA, Matrix.one_mulVec]

private lemma trace_mul_profile (data : WahbaData) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (A * data.attitudeProfileᵀ).trace =
      ∑ i, data.a i * ⟪data.b i, WithLp.toLp 2 (A *ᵥ data.r i)⟫ := by
  simp only [attitudeProfile, Matrix.transpose_sum, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec, Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_vecMulVec,
    Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- For nonempty unit direction pairs with nonnegative weights and an orthogonal real $3×3$
matrix $A$, $L(A)=\sum_i a_i-\operatorname{tr}(AB^T)$ where $B=\sum_i a_i b_i r_i^T$.
No determinant condition on $A$ or normalization of the weights is required.

Sources: Markley, *Statistical Attitude Determination*, Eqs. (1), (3)–(5); *Attitude
Determination Using Two Vector Measurements*, Eqs. (15)–(17). The extension from proper
rotations to all orthogonal matrices is derived here. -/
theorem loss_eq_sum_sub_trace (data : WahbaData) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    data.loss A = (∑ i, data.a i) - (A * data.attitudeProfileᵀ).trace := by
  rw [loss, trace_mul_profile, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_sub_sq_real, data.hb, norm_sq_mulVec A hA, data.hr]
  ring

end WahbaData

end WantedExt.Physics
