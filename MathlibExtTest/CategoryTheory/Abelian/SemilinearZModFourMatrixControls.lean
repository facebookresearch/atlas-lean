/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.SemilinearZModFourMatrixData

/-!
# Actual noncommuting matrix controls after native base scalar restriction

The original \(R=\mathbb Z/4\) source matrices satisfy \(AB=E_{00}\) and
\(BA=E_{11}\). Native degree-zero Ext classes retain those two different source
orders after restriction to the integers. The two output values are one and
zero on the same original vector; no abstract nonzero output is a premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace MathlibExtTest.SemilinearZModFour

local instance : HasExt.{0} (ModuleCat.{0} R) :=
  CategoryTheory.hasExt_of_enoughProjectives (C := ModuleCat.{0} R)
local instance : HasExt.{0} (ModuleCat.{0} ℤ) :=
  CategoryTheory.hasExt_of_enoughProjectives (C := ModuleCat.{0} ℤ)

/-- **The actual upper source matrix is the original unit E₀₁.**
For the original regular `V = R²`, its concrete matrix is \(M(A)=E_{01}\).

Source: derived here.
-/
theorem actual_A_matrix : matrix A = Matrix.single 0 1 (1 : R) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, A, unit, row, column, sample, Matrix.single]

/-- **The actual lower source matrix is the reverse unit E₁₀.**
For the same original `V`, \(M(B)=E_{10}\).

Source: derived here.
-/
theorem actual_B_matrix : matrix B = Matrix.single 1 0 (1 : R) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, B, unit, row, column, sample, Matrix.single]

/-- **The ordered original product is the first coordinate projector.**
For native End multiplication on `V`, \(AB=E_{00}\).

Source: derived here.
-/
theorem actual_AB : A * B = unit 0 0 := by
  apply End.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext k
  change (if k = 0 then (if (1 : Fin 2) = 1 then x 0 else 0) else 0) =
    (if k = 0 then x 0 else 0)
  simp

/-- **The reverse original product is the other coordinate projector.**
For the same native multiplication, \(BA=E_{11}\).

Source: derived here.
-/
theorem actual_BA : B * A = unit 1 1 := by
  apply End.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext k
  change (if k = 1 then (if (0 : Fin 2) = 0 then x 1 else 0) else 0) =
    (if k = 1 then x 1 else 0)
  simp

/-- **The actual upper off-diagonal source operator has square zero.**
On original `V`, \(A^2=0\).

Source: derived here.
-/
theorem actual_A_square_zero : A * A = 0 := by
  apply End.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext k
  change (if k = 0 then (if (1 : Fin 2) = 0 then x 1 else 0) else 0) = 0
  simp

/-- **The native Ext⁰ reader preserves the actual original module morphism.**
For `f : V ⟶ W`, base scalar restriction of `[f]` reads at `x : V` as \(f(x)\).

Source: derived here.
-/
theorem readRestricted_mk₀ (f : V ⟶ W) (x : V) :
    readRestricted ((Ext.mk₀ f).mapExactFunctor F) x = f x := by
  rw [Ext.mapExactFunctor_mk₀]
  change Ext.addEquiv₀ (Ext.mk₀ (F.map f)) (show F.obj V from x) = f x
  rw [show Ext.addEquiv₀ (Ext.mk₀ (F.map f)) = F.map f from
    (Ext.addEquiv₀).apply_symm_apply (F.map f)]
  exact ModuleCat.restrictScalars.map_apply baseMap f x

/-- **The native restricted zero class has zero actual value.**
For original `x : V`, \(read_{\mathbb Z}(0,x)=0\).

Source: derived here.
-/
theorem readRestricted_zero (x : V) :
    readRestricted (0 : Ext.{0} (F.obj V) (F.obj W) 0) x = 0 := by
  change Ext.addEquiv₀ 0 (show F.obj V from x) = 0
  rw [map_zero] <;> rfl

/-- **The original row remains nonzero after exact base scalar restriction.**
The restricted native class of \(\pi_0\) has actual value one on \(s_{0,1}\).

Source: derived here.
-/
theorem restricted_row_one : readRestricted ((rowClass 0).mapExactFunctor F) (sample 0 1) = 1 := by
  exact (readRestricted_mk₀ (row 0) (sample 0 1)).trans (by simp [row, sample])

/-- **One original noncommuting source order has actual restricted value one.**
For \([\pi_0]\), native source precomposition by `AB` followed by base scalar
restriction reads at \(s_{0,1}\) as one.

Source: derived here.
-/
theorem restricted_AB_value :
    readRestricted
      ((Ext.SourceEnd.act V W 0 (MulOpposite.op (A * B)) (rowClass 0)).mapExactFunctor F)
      (sample 0 1) = 1 := by
  change readRestricted
    ((Ext.SourceEnd.act V W 0 (MulOpposite.op (A * B)) (Ext.mk₀ (row 0))).mapExactFunctor F)
    (sample 0 1) = 1
  rw [Ext.SourceEnd.act_mk₀]
  exact (readRestricted_mk₀ ((A * B).asHom ≫ row 0) (sample 0 1)).trans (by
    rw [actual_AB]
    simp [unit, row, column, sample])

/-- **The reverse original source order has actual restricted value zero.**
For the same class and sample, precomposition by `BA` reads as zero after base restriction.

Source: derived here.
-/
theorem restricted_BA_value :
    readRestricted
      ((Ext.SourceEnd.act V W 0 (MulOpposite.op (B * A)) (rowClass 0)).mapExactFunctor F)
      (sample 0 1) = 0 := by
  change readRestricted
    ((Ext.SourceEnd.act V W 0 (MulOpposite.op (B * A)) (Ext.mk₀ (row 0))).mapExactFunctor F)
    (sample 0 1) = 0
  rw [Ext.SourceEnd.act_mk₀]
  exact (readRestricted_mk₀ ((B * A).asHom ≫ row 0) (sample 0 1)).trans (by
    rw [actual_BA]
    simp [unit, row, column, sample])

/-- **The two actual source orders remain different native Ext classes after restriction.**
Their original values at the same \(s_{0,1}\) are one and zero in `R = ZMod 4`.

Source: derived here.
-/
theorem restricted_source_orders_ne :
    (Ext.SourceEnd.act V W 0 (MulOpposite.op (A * B)) (rowClass 0)).mapExactFunctor F ≠
      (Ext.SourceEnd.act V W 0 (MulOpposite.op (B * A)) (rowClass 0)).mapExactFunctor F := by
  intro h
  have hv := congrArg (fun ξ => readRestricted ξ (sample 0 1)) h
  rw [restricted_AB_value, restricted_BA_value] at hv
  exact one_ne_zero hv

/-- **The actual End-ring coefficient change preserves both ordered products.**
For canonical \(\chi\) induced by base restriction, \(\chi(AB)=\chi(A)\chi(B)\)
and \(\chi(BA)=\chi(B)\chi(A)\), with the original native multiplication order.

Source: derived here.
-/
theorem coefficient_change_two_products :
    χ (A * B) = χ A * χ B ∧ χ (B * A) = χ B * χ A :=
  ⟨χ.map_mul A B, χ.map_mul B A⟩

/-- **The actual original source-End change is semilinear in every native Ext degree.**
For `a : (End V)ᵐᵒᵖ` and `ξ` in the existing source-End module,
\(F_*(a\xi)=\chi^{op}(a)F_*\xi\), with no assumed inverse coefficient map.

Source: derived here.
-/
theorem actual_all_degree_semilinearity (n : ℕ) (a : (End V)ᵐᵒᵖ)
    (ξ : Ext.SourceEnd.object V n W) :
    (show Ext.SourceEnd.object (F.obj V) n (F.obj W) from
      (show Ext.{0} V W n from a • ξ).mapExactFunctor F) =
        χ.op a • (show Ext.SourceEnd.object (F.obj V) n (F.obj W) from
          (show Ext.{0} V W n from ξ).mapExactFunctor F) :=
  Ext.CoefficientInterchange.scalarRestriction_source_semilinear baseMap V W n a ξ

end MathlibExtTest.SemilinearZModFour
