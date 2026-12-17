/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.FiniteBiproductMatrixCoefficientMaps

/-!
**Single entries and ordered products in finite Yoneda matrices.**

Let $B_X,B_Y,B_Z$ be finite bicones in an abelian category with the stated
Ext universe. The entry $e\in\operatorname{Ext}^n(X_i,Y_j)$ embeds as
$(\iota_j)_*(\pi_i)^*e$. Its matrix has this original entry at $(i,j)$
and vanishes in every other row or column.

Two embedded entries multiply through their original middle components.
At a matching index their product is the embedded Yoneda product; at
different indices it is zero. These are statements about the original Ext
classes and the original bicone projections and inclusions.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped BigOperators

namespace CategoryTheory.Ext

universe uC vC w uI uJ uK

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{w} C]
  {I : Type uI} [Fintype I] {J : Type uJ} [Fintype J] {K : Type uK} [Fintype K]
  {X : I → C} {Y : J → C} {Z : K → C}
  {BX : Bicone X} {BY : Bicone Y} {BZ : Bicone Z}

/-- **Embed one original Ext entry by its source projection and target inclusion.**

For $e\in\operatorname{Ext}^n(X_i,Y_j)$, the embedded class is
$(\iota_j)_*(\pi_i)^*e\in\operatorname{Ext}^n(B_X,B_Y)$.

Source: derived here.
-/
def finiteBiproductEntry (i : I) (j : J) {n : ℕ} (e : Ext.{w} (X i) (Y j) n) :
    Ext.{w} BX.pt BY.pt n :=
  ((Ext.mk₀ (BX.π i)).comp e (zero_add n)).comp (Ext.mk₀ (BY.ι j)) (add_zero n)

/-- **Read an embedded entry using the two original bicone faces.**

At $(k,l)$, the entry is obtained from $e$ by pullback along
$\pi_i\circ\iota_k$ and postcomposition along $\pi_l\circ\iota_j$.

Source: derived here.
-/
theorem finiteBiproductEntry_apply (hX : BX.IsBilimit) (hY : BY.IsBilimit)
    (i : I) (j : J) {n : ℕ} (e : Ext.{w} (X i) (Y j) n) (k : I) (l : J) :
    finiteBiproductMatrixAddEquiv hX hY n (finiteBiproductEntry i j e) k l =
      ((Ext.mk₀ (BX.ι k ≫ BX.π i)).comp e (zero_add n)).comp
        (Ext.mk₀ (BY.ι j ≫ BY.π l)) (add_zero n) := by
  rw [finiteBiproductMatrixAddEquiv_apply, finiteBiproductEntry, mk₀_source_comp,
    Ext.mk₀_comp_mk₀_assoc, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

/-- **The original position of an embedded Ext entry reads the original class.**

The bicone identities $\pi_i\circ\iota_i=1$ and
$\pi_j\circ\iota_j=1$ make the $(i,j)$ entry equal to $e$.

Source: derived here.
-/
theorem finiteBiproductEntry_apply_self (hX : BX.IsBilimit) (hY : BY.IsBilimit)
    (i : I) (j : J) {n : ℕ} (e : Ext.{w} (X i) (Y j) n) :
    finiteBiproductMatrixAddEquiv hX hY n (finiteBiproductEntry i j e) i j = e := by
  simp only [finiteBiproductEntry_apply, bicone_ι_π_self,
    Ext.mk₀_id_comp, Ext.comp_mk₀_id]

/-- **An embedded Ext entry vanishes in every other source row.**

For $k\ne i$, the original bicone face $\pi_i\circ\iota_k$ is
zero, so every target component of that row vanishes.

Source: derived here.
-/
theorem finiteBiproductEntry_apply_of_row_ne (hX : BX.IsBilimit) (hY : BY.IsBilimit)
    (i : I) (j : J) {n : ℕ} (e : Ext.{w} (X i) (Y j) n)
    (k : I) (l : J) (hki : k ≠ i) :
    finiteBiproductMatrixAddEquiv hX hY n (finiteBiproductEntry i j e) k l = 0 := by
  rw [finiteBiproductEntry_apply, bicone_ι_π_ne BX hki]
  simp only [Ext.mk₀_zero, Ext.zero_comp]

/-- **An embedded Ext entry vanishes in every other target column.**

For $j\ne l$, the original bicone face $\pi_l\circ\iota_j$ is
zero, so every source component of that column vanishes.

Source: derived here.
-/
theorem finiteBiproductEntry_apply_of_column_ne (hX : BX.IsBilimit) (hY : BY.IsBilimit)
    (i : I) (j : J) {n : ℕ} (e : Ext.{w} (X i) (Y j) n)
    (k : I) (l : J) (hjl : j ≠ l) :
    finiteBiproductMatrixAddEquiv hX hY n (finiteBiproductEntry i j e) k l = 0 := by
  rw [finiteBiproductEntry_apply, bicone_ι_π_ne BY hjl]
  simp only [Ext.mk₀_zero, Ext.comp_zero]

/-- **Embedding an Ext entry is injective.**

The $(i,j)$ matrix reader is a left inverse to the embedding of
$\operatorname{Ext}^n(X_i,Y_j)$ into $\operatorname{Ext}^n(B_X,B_Y)$.

Source: derived here.
-/
theorem finiteBiproductEntry_injective (hX : BX.IsBilimit) (hY : BY.IsBilimit)
    (i : I) (j : J) (n : ℕ) :
    Function.Injective (finiteBiproductEntry (BX := BX) (BY := BY) i j
      (n := n)) := by
  intro e f h
  simpa only [finiteBiproductEntry_apply_self] using
    congrArg (fun a => finiteBiproductMatrixAddEquiv hX hY n a i j) h

/-- **An embedded Ext entry is zero exactly when the original entry is zero.**

The original source and target projections detect nonzero classes in every
natural degree; no additional Ext computation is required.

Source: derived here.
-/
theorem finiteBiproductEntry_eq_zero_iff (hX : BX.IsBilimit) (hY : BY.IsBilimit)
    (i : I) (j : J) {n : ℕ} (e : Ext.{w} (X i) (Y j) n) :
    finiteBiproductEntry (BX := BX) (BY := BY) i j e = 0 ↔ e = 0 := by
  have hz : finiteBiproductEntry (BX := BX) (BY := BY) i j
      (0 : Ext.{w} (X i) (Y j) n) = 0 := by
    simp [finiteBiproductEntry]
  constructor
  · intro h
    exact finiteBiproductEntry_injective hX hY i j n (h.trans hz.symm)
  · rintro rfl
    exact hz

/-- **Matching embedded entries compose to the embedded original Yoneda product.**

For $e\in\operatorname{Ext}^p(X_i,Y_j)$ and
$f\in\operatorname{Ext}^q(Y_j,Z_l)$ with $p+q=n$, the middle face
$\pi_j\circ\iota_j=1$ gives the original ordered product $e\circledast f$.

Source: derived here.
-/
theorem finiteBiproductEntry_comp_same (i : I) (j : J) (l : K) {p q n : ℕ}
    (e : Ext.{w} (X i) (Y j) p) (f : Ext.{w} (Y j) (Z l) q) (h : p + q = n) :
    (finiteBiproductEntry (BX := BX) (BY := BY) i j e).comp
        (finiteBiproductEntry (BX := BY) (BY := BZ) j l f) h =
      finiteBiproductEntry (BX := BX) (BY := BZ) i l (e.comp f h) := by
  unfold finiteBiproductEntry
  rw [← Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, bicone_ι_π_self, Ext.mk₀_id_comp, ← mk₀_source_comp]

/-- **Embedded entries with different middle indices have zero Yoneda product.**

For $j\ne k$, the original middle face $\pi_k\circ\iota_j=0$
annihilates the composition of the $(i,j)$ and $(k,l)$ entries.

Source: derived here.
-/
theorem finiteBiproductEntry_comp_of_ne (i : I) (j k : J) (l : K) {p q n : ℕ}
    (e : Ext.{w} (X i) (Y j) p) (f : Ext.{w} (Y k) (Z l) q)
    (h : p + q = n) (hjk : j ≠ k) :
    (finiteBiproductEntry (BX := BX) (BY := BY) i j e).comp
      (finiteBiproductEntry (BX := BY) (BY := BZ) k l f) h = 0 := by
  unfold finiteBiproductEntry
  rw [← Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, bicone_ι_π_ne BY hjk]
  simp only [Ext.mk₀_zero, Ext.zero_comp, Ext.comp_zero]

end CategoryTheory.Ext
