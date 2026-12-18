/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceConstantReaders
public import MathlibExt.CategoryTheory.Limits.Shapes.CofinalIntegerProductTailComparisonComposition
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.Grp.Limits
meta import Lean.Elab.Tactic.Omega

/-!
# Nonidentity integer readers of actual sparse Roos maps

For the original constant integer tower, selecting even coordinates reads one
on the unit diagonal. The actual finite-defect map reads two. Selecting every
third coordinate reads three. These are values of the actual categorical maps,
not a separate finite model or an assumed comparison outcome.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.SequentialSubsequence

namespace MathlibExtTest.SequentialSubsequenceInteger

/-- **Original integer coefficient object.**
$Z=\mathbb Z$ is the native additive-group object.

Source: derived here.
-/
abbrev Z : AddCommGrpCat := AddCommGrpCat.of ℤ
/-- **Original constant integer inverse tower.**
$T$ has object $Z=\mathbb Z$ and identity transitions at every natural stage.

Source: derived here.
-/
abbrev T : ℕᵒᵖ ⥤ AddCommGrpCat := (Functor.const ℕᵒᵖ).obj Z

/-- **Even index map.**
$r(n)=2n$ selects every second stage of the original integer tower.

Source: derived here.
-/
def evenIndex (n : ℕ) : ℕ := 2 * n

/-- **Monotonicity of even index selection.**
For $n\le m$ in $\mathbb N$, $2n\le2m$.

Source: derived here.
-/
theorem evenIndex_monotone : Monotone evenIndex := by
  intro n m h
  exact Nat.mul_le_mul_left 2 h

/-- **Cofinality of even index selection.**
For every $n\in\mathbb N$ there is $m$ with $n\le2m$, preserving the actual index map.

Source: derived here.
-/
theorem evenIndex_cofinal : ∀ n : ℕ, ∃ m : ℕ, n ≤ evenIndex m := by
  intro n
  exact ⟨n, by dsimp [evenIndex]; omega⟩

/-- **Triple index map.**
$r(n)=3n$ selects every third stage of the original integer tower.

Source: derived here.
-/
def tripleIndex (n : ℕ) : ℕ := 3 * n

/-- **Monotonicity of triple index selection.**
For $n\le m$ in $\mathbb N$, $3n\le3m$.

Source: derived here.
-/
theorem tripleIndex_monotone : Monotone tripleIndex := by
  intro n m h
  exact Nat.mul_le_mul_left 3 h

/-- **Even-subsequence product restriction reads the unit integer.**
Let $Z=\mathbb Z$, $T$ its native constant inverse tower,
$r(n)=2n$ and $\Delta_Z$ its original unit diagonal. Then
$\Delta_Z;R_r;\pi_0=\mathrm{id}_Z$.

Source: derived here.
-/
theorem even_selection_unit :
    constantDiagonal Z ≫ productRestriction evenIndex_monotone.functor.op T ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙ T).obj (op n)) 0 = 𝟙 Z :=
  constantDiagonal_productRestriction evenIndex evenIndex_monotone Z 0

/-- **Even-subsequence finite-defect map reads two.**
For the same $Z,T,r$, $\Delta_Z;Q_r;\pi_0=2\,\mathrm{id}_Z$.
This is the actual finite transported interval of length two.

Source: derived here.
-/
theorem even_defect_unit :
    constantDiagonal Z ≫ defectRestriction evenIndex evenIndex_monotone T ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙ T).obj (op n)) 0 =
      (2 : ℕ) • 𝟙 Z := by
  simpa only [evenIndex, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.sub_zero] using
    constantDiagonal_defectRestriction evenIndex evenIndex_monotone Z 0

/-- **Original even restriction has value one on the unit.**
For the actual categorical composite $\Delta_Z;R_r;\pi_0$, evaluation at
$1\in\mathbb Z$ is $1$.

Source: derived here.
-/
theorem even_selection_value :
    (constantDiagonal Z ≫ productRestriction evenIndex_monotone.functor.op T ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙ T).obj (op n)) 0) (1 : ℤ) = 1 := by
  simpa only [AddCommGrpCat.id_apply] using congrArg (fun f => f (1 : ℤ)) even_selection_unit

/-- **Original even finite-defect map has value two on the unit.**
For the actual categorical composite $\Delta_Z;Q_r;\pi_0$, evaluation at
$1\in\mathbb Z$ is $2$.

Source: derived here.
-/
theorem even_defect_value :
    (constantDiagonal Z ≫ defectRestriction evenIndex evenIndex_monotone T ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙ T).obj (op n)) 0) (1 : ℤ) = 2 := by
  simpa only [even_defect_unit] using (by decide : (2 : ℕ) • (1 : ℤ) = 2)

/-- **Sparse finite-defect comparison differs from product restriction.**
For the native integer constant tower $T$ and $r(n)=2n$, $Q_r\ne R_r$.
The original unit diagonal and zero-th coordinate witness values $2\ne1$.

Source: derived here.
-/
theorem even_defect_ne_selection :
    defectRestriction evenIndex evenIndex_monotone T ≠
      productRestriction evenIndex_monotone.functor.op T := by
  intro h
  have hh := congrArg (fun f =>
    (constantDiagonal Z ≫ f ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙ T).obj (op n)) 0) (1 : ℤ)) h
  rw [even_defect_value, even_selection_value] at hh
  exact (by decide : (2 : ℤ) ≠ 1) hh

/-- **Triple-subsequence finite-defect map reads three.**
For $Z=\mathbb Z$, its original constant tower $T$ and $r(n)=3n$,
$\Delta_Z;Q_r;\pi_0=3\,\mathrm{id}_Z$.

Source: derived here.
-/
theorem triple_defect_unit :
    constantDiagonal Z ≫ defectRestriction tripleIndex tripleIndex_monotone T ≫
      Pi.π (fun n : ℕ => (tripleIndex_monotone.functor.op ⋙ T).obj (op n)) 0 =
      (3 : ℕ) • 𝟙 Z := by
  simpa only [tripleIndex, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.sub_zero] using
    constantDiagonal_defectRestriction tripleIndex tripleIndex_monotone Z 0

/-- **Actual positive sparse maps have distinct integer values.**
For the native integer tower $T$, the even and triple finite-defect composites
on the original diagonal and zero-th coordinate evaluate to $2$ and $3$ at $1$.
Their two numerical readers are distinct.

Source: derived here.
-/
theorem even_triple_values_distinct :
    (constantDiagonal Z ≫ defectRestriction evenIndex evenIndex_monotone T ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙ T).obj (op n)) 0) (1 : ℤ) ≠
    (constantDiagonal Z ≫ defectRestriction tripleIndex tripleIndex_monotone T ≫
      Pi.π (fun n : ℕ => (tripleIndex_monotone.functor.op ⋙ T).obj (op n)) 0) (1 : ℤ) := by
  simpa only [even_defect_unit, triple_defect_unit] using
    (by decide : (2 : ℕ) • (1 : ℤ) ≠ (3 : ℕ) • (1 : ℤ))

end MathlibExtTest.SequentialSubsequenceInteger
