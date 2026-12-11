/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Left translation of functions on a finite group

For a group `G`, `leftTranslate s f = fun g => f (s * g)` is the left translation of a function
`f : G → E` by `s`. When `G` is finite and `E` is a seminormed group it preserves the `L²` norm
`‖WithLp.toLp 2 f‖ = √(∑ g, ‖f g‖²)` (`norm_toLp_leftTranslate`), and the displacement
`‖WithLp.toLp 2 (leftTranslate s f - f)‖` is subadditive along products
(`norm_toLp_leftTranslate_mul_sub_le`, `norm_toLp_leftTranslate_list_prod_sub_le`). These are the
facts about almost-invariant vectors of the left-regular representation used in proofs of
property (T) type spectral gaps.

`leftTranslate (s * u) = leftTranslate u ∘ leftTranslate s` (`leftTranslate_mul`): with the
convention `f (s * g)`, left translation is an action of the opposite group. It is Mathlib's
domain action `DomMulAct.mk s • f` (`leftTranslate_eq_domMulAct_smul`); the separate definition
keeps the formulas `f (s * g)` of the proofs that use it without unfolding `DomMulAct`.

For real functions, `sq_norm_toLp_eq_sum_sq` and `sum_abs_mul_abs_le_norm_toLp_mul` express the
`L²` norm and the Cauchy–Schwarz inequality through `WithLp.toLp 2`.
-/

namespace MathlibExt.GroupTheory.PropertyT

variable {G E : Type*} [Group G]

/-- **Left translation.** `leftTranslate s f g = f (s * g)`. -/
def leftTranslate (s : G) (f : G → E) : G → E :=
  fun g => f (s * g)

@[simp] theorem leftTranslate_apply (s : G) (f : G → E) (g : G) :
    leftTranslate s f g = f (s * g) :=
  rfl

theorem leftTranslate_mul (s u : G) (f : G → E) :
    leftTranslate (s * u) f = leftTranslate u (leftTranslate s f) := by
  funext g
  simp [mul_assoc]

@[simp] theorem leftTranslate_one (f : G → E) : leftTranslate 1 f = f := by
  funext g
  simp

theorem leftTranslate_sub [Sub E] (s : G) (f h : G → E) :
    leftTranslate s (f - h) = leftTranslate s f - leftTranslate s h :=
  rfl

theorem leftTranslate_add [Add E] (s : G) (f h : G → E) :
    leftTranslate s (f + h) = leftTranslate s f + leftTranslate s h :=
  rfl

/-- Left translation is the domain action of `DomMulAct.mk s`. -/
theorem leftTranslate_eq_domMulAct_smul (s : G) (f : G → E) :
    leftTranslate s f = DomMulAct.mk s • f := by
  funext g
  simp [DomMulAct.smul_apply]

variable [Fintype G] [SeminormedAddCommGroup E]

/-- Left translation preserves the `L²` norm. -/
@[simp] theorem norm_toLp_leftTranslate (s : G) (f : G → E) :
    ‖WithLp.toLp 2 (leftTranslate s f)‖ = ‖WithLp.toLp 2 f‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft s) (fun g => ‖f g‖ ^ 2)

/-- Displacements add up along products: the displacement of `f` by `s * u` is at most the sum of
its displacements by `s` and by `u`. -/
theorem norm_toLp_leftTranslate_mul_sub_le (s u : G) (f : G → E) :
    ‖WithLp.toLp 2 (leftTranslate (s * u) f - f)‖ ≤
      ‖WithLp.toLp 2 (leftTranslate s f - f)‖ + ‖WithLp.toLp 2 (leftTranslate u f - f)‖ := by
  have : leftTranslate (s * u) f - f =
      leftTranslate u (leftTranslate s f - f) + (leftTranslate u f - f) := by
    rw [leftTranslate_mul, leftTranslate_sub]
    abel
  rw [this, WithLp.toLp_add]
  exact (norm_add_le _ _).trans (by rw [norm_toLp_leftTranslate])

/-- Displacements add up along a list product. -/
theorem norm_toLp_leftTranslate_list_prod_sub_le (l : List G) (f : G → E) :
    ‖WithLp.toLp 2 (leftTranslate l.prod f - f)‖ ≤
      (l.map fun s => ‖WithLp.toLp 2 (leftTranslate s f - f)‖).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    exact (norm_toLp_leftTranslate_mul_sub_le _ _ _).trans (by linarith)

/-- `f` is displaced by `s⁻¹` as much as by `s`. -/
theorem norm_toLp_leftTranslate_inv_sub (s : G) (f : G → E) :
    ‖WithLp.toLp 2 (leftTranslate s⁻¹ f - f)‖ = ‖WithLp.toLp 2 (leftTranslate s f - f)‖ := by
  rw [← norm_toLp_leftTranslate s, leftTranslate_sub, ← leftTranslate_mul, inv_mul_cancel,
    leftTranslate_one, ← norm_neg, ← WithLp.toLp_neg, neg_sub]

section Real

variable {α : Type*} [Fintype α]

/-- The squared `L²` norm of a real function is the sum of the squares of its values. -/
theorem sq_norm_toLp_eq_sum_sq (u : α → ℝ) : ‖WithLp.toLp 2 u‖ ^ 2 = ∑ x, u x ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

/-- **Cauchy–Schwarz for real functions**, through the `L²` norms. -/
theorem sum_abs_mul_abs_le_norm_toLp_mul (u v : α → ℝ) :
    ∑ x, |u x| * |v x| ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  simpa [PiLp.norm_eq_of_L2, Real.norm_eq_abs, sq_abs] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => |u x|) (fun x => |v x|)

end Real

end MathlibExt.GroupTheory.PropertyT

end
