/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodTwoKernelModel
public meta import Mathlib.Tactic

/-!
# Actual period-two limit model for a zero homogeneous endomorphism

If the homogeneous left bond is zero, its actual inverse limit is a zero
object. The finite relation becomes \(m=w_0(c)\), so its kernel is the original
right module \(N\). The resulting middle limit has even components
\((w_0(c),c)\) and odd components \((w_1(c),c)\).

All modules and word maps are arbitrary over an arbitrary ring. This supplies
an explicit zero-left-limit family without a vanishing assumption.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodTwo

variable {R : Type uR} [Ring R]

/-- **Zero left bond gives an actual zero limit.** For any module \(M\),
every native limit leg of the homogeneous zero-bond tower is zero by successor
coherence. The chosen limit is therefore a zero object.

Source: derived here. -/
theorem zeroLeftLimit_isZero (M : ModuleCat.{vM} R) :
    IsZero (limit (leftTower M (0 : M ⟶ M))) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono (sequentialLimitToProduct (leftTower M (0 : M ⟶ M)))).mp
  rw [Category.id_comp, zero_comp]
  apply Pi.hom_ext
  intro n
  rw [sequentialLimitToProduct_π, zero_comp]
  have hw := limit.w (leftTower M (0 : M ⟶ M)) (homOfLE (Nat.le_succ n)).op
  rw [leftTower_step, comp_zero] at hw
  exact hw.symm

/-- **The actual zero-bond relation kernel is the right module.** For
arbitrary \(M,N,w_0,w_1\), the relation is \(m-w_0(c)=0\). Second projection
is inverse to \(c\mapsto(w_0(c),c)\), with the original carrier universes.

Source: derived here. -/
def zeroKernelIso (M N : ModuleCat.{vM} R) (w₀ w₁ : N ⟶ M) :
    kernelModule M N (0 : M ⟶ M) w₀ w₁ ≅ N where
  hom := ModuleCat.ofHom
    { toFun := fun z => z.val.2
      map_add' := by intro a b; rfl
      map_smul' := by intro r a; rfl }
  inv := ModuleCat.ofHom
    { toFun := fun c => ⟨(w₀.hom c, c), by
        change w₀.hom c - 0 - w₀.hom c - 0 = 0
        simp⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        apply Prod.ext
        · exact w₀.hom.map_add _ _
        · rfl
      map_smul' := by
        intro r a
        apply Subtype.ext
        apply Prod.ext
        · exact w₀.hom.map_smul _ _
        · rfl }
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · have hz := z.property
      change z.val.1 - 0 - w₀.hom z.val.2 - 0 = 0 at hz
      have he0 : z.val.1 - w₀.hom z.val.2 = 0 := by simpa using hz
      have he : z.val.1 = w₀.hom z.val.2 := sub_eq_zero.mp he0
      exact he.symm
    · rfl
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

/-- **Actual right-module model of the zero-bond middle limit.** With
arbitrary word maps, combine the proved zero-left-limit kernel model with
the graph-kernel isomorphism. The original chosen middle limit is retained.

Source: derived here. -/
def zeroMiddleLimitIso (M N : ModuleCat.{vM} R) (w₀ w₁ : N ⟶ M) :
    limit (tower M N (0 : M ⟶ M) w₀ w₁) ≅ N :=
  limitKernelModuleIso M N 0 w₀ w₁ (zeroLeftLimit_isZero M) ≪≫ zeroKernelIso M N w₀ w₁

/-- **Every zero-bond inverse component.** For \(c\in N\), the actual
inverse limit-model map has component \((w_0(c),c)\) at even indices and
\((w_1(c),c)\) at odd indices, with arbitrary modules over an arbitrary ring.

Source: derived here. -/
theorem zeroMiddleLimitIso_inv_apply (M N : ModuleCat.{vM} R) (w₀ w₁ : N ⟶ M)
    (n : ℕ) (c : N) :
    ((zeroMiddleLimitIso M N w₀ w₁).inv ≫
      limit.π (tower M N (0 : M ⟶ M) w₀ w₁) (op n)).hom c =
      (if n % 2 = 0 then w₀.hom c else w₁.hom c, c) := by
  change (((zeroKernelIso M N w₀ w₁).inv ≫ kernelToLimit M N 0 w₀ w₁) ≫ _).hom c = _
  rw [Category.assoc, kernelToLimit_π]
  by_cases hn : n % 2 = 0
  · simp only [component, if_pos hn]
    rfl
  · simp only [component, if_neg hn]
    change (0 + w₁.hom c, c) = _
    simp

end CategoryTheory.Limits.PeriodTwo
