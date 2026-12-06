/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Semidefinite relaxation for steady-state data consistency

The convex (semidefinite) relaxation of the mass-action steady-state consistency problem
and its weak-duality infeasibility certificate, after Kuepfer–Sauer–Parrilo (2007).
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
theorem_wanted semidefiniteRelaxation_dataConsistency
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

end WantedExt.Biology.SteadyStateDataConsistencyWanted
