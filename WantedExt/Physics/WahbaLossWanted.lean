/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Filter.Extr

/-! # Wahba's loss function -/

namespace WantedExt.Physics

/-- For $n \ge 1$, Wahba data consist of $n$ pairs of unit vectors $b_i,r_i\in\mathbb R^3$ giving
corresponding body-frame and reference-frame directions, respectively, and a nonnegative real weight
$a_i$ for each pair. -/
public structure WahbaData where
  n : ℕ
  hn : 1 ≤ n
  b : Fin n → EuclideanSpace ℝ (Fin 3)
  r : Fin n → EuclideanSpace ℝ (Fin 3)
  hb : ∀ i, ‖b i‖ = 1
  hr : ∀ i, ‖r i‖ = 1
  a : Fin n → ℝ
  ha : ∀ i, 0 ≤ a i

/-- For fixed Wahba data, this is the type of real-valued functions $L$ on real $3\times3$ matrices
such that $L(A)=\tfrac12\sum_{i=1}^{n}a_i\lVert b_i-A r_i\rVert_2^2$ for every matrix $A$, where
$\lVert\cdot\rVert_2$ is the Euclidean norm. -/
@[expose] public def WahbaData.LossFunction (data : WahbaData) : Type :=
  { L : Matrix (Fin 3) (Fin 3) ℝ → ℝ //
    ∀ A, L A = 1 / 2 * ∑ i, data.a i *
      ‖data.b i - WithLp.toLp 2 (A.mulVec (data.r i))‖ ^ 2 }

/-- An optimal attitude matrix belongs to `SO(3)` and attains the least Wahba loss there. -/
public def WahbaData.IsOptimalAttitudeMatrix (data : WahbaData) (L : data.LossFunction)
    (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
    IsMinOn L.val (Matrix.specialOrthogonalGroup (Fin 3) ℝ) A

/-- For admissible observations `data`, construct Wahba's loss function
`L(A) = ½ ∑ i, a i ‖b i - A r i‖²` on all real `3 × 3` matrices, with the Euclidean norm.
The data require at least one observation, unit body-frame and reference-frame vectors of
the same directions, and nonnegative weights; zero weights are allowed. Multiplication
`A r i` maps reference-frame components to body-frame components. Wahba's problem minimizes
this loss over `SO(3) = {A | Aᵀ * A = I, det A = 1}`; `data.IsOptimalAttitudeMatrix L A`
means that `A` belongs to this group and attains the minimum there.

Sources: G. Wahba, *A least squares estimate of satellite attitude*, SIAM Review 7(3) (1965),
409; F. L. Markley, *Statistical Attitude Determination*, section "Single Frame Methods",
subsection "Wahba's Problem", Eqs. (1)–(2), https://ntrs.nasa.gov/citations/20180000027;
F. L. Markley, *Attitude Determination Using Two Vector Measurements* (1998), Introduction
and section "The Optimal Solution", Eq. (15), https://ntrs.nasa.gov/citations/19990052720. -/
public def_wanted wahba_loss_function (data : WahbaData) : data.LossFunction

end WantedExt.Physics
