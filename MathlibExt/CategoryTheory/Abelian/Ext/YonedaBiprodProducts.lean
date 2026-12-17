/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.YonedaCorners

/-!
# Yoneda multiplication through a binary direct sum

In an abelian category, a Yoneda product through a binary biproduct $A\oplus B$ is
the sum of its two original coordinate products. Restricting an arbitrary source corner
and target corner gives the corresponding matrix multiplication law in every Ext degree.

The formula uses the original inclusions and projections and the identity decomposition
$1_{A\oplus B}=\iota_A\pi_A+\iota_B\pi_B$. It composes the existing Ext maps and
binary-biproduct charts; it introduces no new Ext model or comparison isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w u v

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {X A B Z W V : C}

/-- **The two original coordinate products.** For
$\alpha\in\operatorname{Ext}^p(X,A\oplus B)$ and
$\beta\in\operatorname{Ext}^q(A\oplus B,Z)$, their Yoneda product is the sum of the
products through $A$ and $B$, using the original projections and inclusions.

Source: derived here.
-/
theorem yoneda_biprod_middle {p q t : ℕ}
    (α : Ext.{w} X (A ⊞ B) p) (β : Ext.{w} (A ⊞ B) Z q) (h : p + q = t) :
    α.comp β h =
      (α.comp (Ext.mk₀ biprod.fst) (add_zero p)).comp
          ((Ext.mk₀ biprod.inl).comp β (zero_add q)) h +
        (α.comp (Ext.mk₀ biprod.snd) (add_zero p)).comp
          ((Ext.mk₀ biprod.inr).comp β (zero_add q)) h := by
  symm
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, ← Ext.comp_add,
    ← Ext.add_comp, ← Ext.mk₀_add, biprod.total, Ext.mk₀_id_comp]

/-- **Every source/target matrix corner.** For a Yoneda product through $A\oplus B$
and original morphisms $i:W\to X$, $\pi:Z\to V$, the $i,\pi$ corner is the sum of
the two coordinate products through the original biproduct inclusions and projections.

Source: derived here.
-/
theorem yoneda_biprod_corner (i : W ⟶ X) (π : Z ⟶ V) {p q t : ℕ}
    (α : Ext.{w} X (A ⊞ B) p) (β : Ext.{w} (A ⊞ B) Z q) (h : p + q = t) :
    ((Ext.mk₀ i).comp (α.comp β h) (zero_add t)).comp (Ext.mk₀ π) (add_zero t) =
      (((Ext.mk₀ i).comp α (zero_add p)).comp (Ext.mk₀ biprod.fst) (add_zero p)).comp
          ((Ext.mk₀ biprod.inl).comp (β.comp (Ext.mk₀ π) (add_zero q)) (zero_add q)) h +
        (((Ext.mk₀ i).comp α (zero_add p)).comp (Ext.mk₀ biprod.snd) (add_zero p)).comp
          ((Ext.mk₀ biprod.inr).comp (β.comp (Ext.mk₀ π) (add_zero q)) (zero_add q)) h := by
  rw [← yoneda_mk₀_comp_assoc, Ext.comp_assoc_of_third_deg_zero]
  exact yoneda_biprod_middle ((Ext.mk₀ i).comp α (zero_add p))
    (β.comp (Ext.mk₀ π) (add_zero q)) h

end CategoryTheory.Abelian.Ext
