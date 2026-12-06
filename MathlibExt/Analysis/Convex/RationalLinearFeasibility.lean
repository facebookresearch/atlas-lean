/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.LinearProgrammingBasic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Rational witnesses for linear programs

A real basic point of a standard-form equality system with rational data is rational.
In particular, existence of a nonnegative real solution implies existence of a nonnegative
rational solution. These are existence results; they give no algorithm or denominator bound.

Source: M. X. Goemans, *Linear Programming*, MIT 18.415/6.854 (1994), §11.2, Theorem 15
(rationality part; here input coefficients may be rational).
-/

public section

namespace MathlibExt.Analysis.Convex.LPBasic

open scoped Matrix

variable {ι κ : Type*} [Fintype ι]

/-- A rational linear system commutes with any rational linear functional on the scalars. -/
private theorem project_row (f : ℝ →ₗ[ℚ] ℚ) (A : Matrix κ ι ℚ) (z : ι → ℝ) (k : κ) :
    f (((A.map (↑) : Matrix κ ι ℝ) *ᵥ z) k) = (A *ᵥ (f ∘ z)) k := by
  change f (∑ j, (A k j : ℝ) * z j) = ∑ j, A k j * f (z j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by simpa [Rat.smul_def] using f.map_smul (A k j) (z j)

/-- At a basic point of `Ax = b` with rational data, every coordinate is rational. No strict
positivity or full-row-rank condition is needed. -/
theorem IsBasicPt.exists_rat_of_mulVec_eq (A : Matrix κ ι ℚ) (b : κ → ℚ) {z : ι → ℝ}
    (hz : IsBasicPt (A.map (↑) : Matrix κ ι ℝ).mulVecLin z)
    (heq : (A.map (↑) : Matrix κ ι ℝ) *ᵥ z = fun i => (b i : ℝ)) :
    ∃ q : ι → ℚ, (∀ i, (q i : ℝ) = z i) ∧ A *ᵥ q = b := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hfix (r : ℚ) : f (r : ℝ) = r := by
    simpa [Rat.smul_def, hf] using f.map_smul r (1 : ℝ)
  have hq : A *ᵥ (f ∘ z) = b := by
    funext k
    rw [← project_row, heq, hfix]
  have hcast : (A.map (↑) : Matrix κ ι ℝ) *ᵥ (fun i => (f (z i) : ℝ)) = fun i => (b i : ℝ) := by
    funext i
    exact ((Rat.castHom ℝ).map_mulVec A (f ∘ z) i).symm.trans
      (congrArg (Rat.castHom ℝ) (congrFun hq i))
  have hzero := hz (z - fun i => (f (z i) : ℝ)) (by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_sub, heq, hcast, sub_self])
    (fun i hi => by simp [hi])
  exact ⟨f ∘ z, fun i => (sub_eq_zero.mp (congrFun hzero i)).symm, hq⟩

/-- A standard-form equality system with rational coefficients has a nonnegative rational
solution whenever it has a nonnegative real solution. The real point need not itself be rational. -/
theorem exists_rat_nonneg_mulVec_eq (A : Matrix κ ι ℚ) (b : κ → ℚ) {x : ι → ℝ}
    (hx : 0 ≤ x) (hAx : (A.map (↑) : Matrix κ ι ℝ) *ᵥ x = fun i => (b i : ℝ)) :
    ∃ q : ι → ℚ, 0 ≤ q ∧ A *ᵥ q = b := by
  obtain ⟨z, hz, hAz, -, hbasic⟩ := exists_basic_optimal (A.map (↑) : Matrix κ ι ℝ).mulVecLin
    (0 : (ι → ℝ) →ₗ[ℝ] ℝ) (fun i => (b i : ℝ)) hx hAx (fun _ _ _ => le_rfl)
  obtain ⟨q, hq, hAq⟩ := hbasic.exists_rat_of_mulVec_eq A b hAz
  exact ⟨q, fun i => by exact_mod_cast (hq i ▸ hz i : (0 : ℝ) ≤ q i), hAq⟩

variable [Finite κ]

/-- A finite system `A *ᵥ x ≤ b` with rational matrix `A` and right-hand side `b` has a
nonnegative rational solution whenever it has a nonnegative real solution. -/
theorem exists_rat_nonneg_mulVec_le (A : Matrix κ ι ℚ) (b : κ → ℚ) {x : ι → ℝ}
    (hx : 0 ≤ x) (hAx : (A.map (↑) : Matrix κ ι ℝ) *ᵥ x ≤ fun i => (b i : ℝ)) :
    ∃ q : ι → ℚ, 0 ≤ q ∧ A *ᵥ q ≤ b := by
  classical
  let _ := Fintype.ofFinite κ
  let slack : κ → ℝ := (fun i => (b i : ℝ)) - (A.map (↑) : Matrix κ ι ℝ) *ᵥ x
  have hs : 0 ≤ slack := sub_nonneg.mpr hAx
  have hz : 0 ≤ Sum.elim x slack := by
    rintro (i | k)
    · exact hx i
    · exact hs k
  have hId : (1 : Matrix κ κ ℚ).map ((↑) : ℚ → ℝ) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.map_apply, Matrix.one_apply, h]
  have hEq : ((Matrix.fromCols A 1).map ((↑) : ℚ → ℝ)) *ᵥ Sum.elim x slack =
      fun i => (b i : ℝ) := by
    rw [Matrix.fromCols_map, hId, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec]
    exact add_sub_cancel _ _
  obtain ⟨v, hv, he⟩ := exists_rat_nonneg_mulVec_eq (Matrix.fromCols A 1) b hz hEq
  rw [Matrix.fromCols_mulVec, Matrix.one_mulVec] at he
  exact ⟨v ∘ Sum.inl, fun i => hv (.inl i), he ▸ le_add_of_nonneg_right (fun k => hv (.inr k))⟩

end MathlibExt.Analysis.Convex.LPBasic
