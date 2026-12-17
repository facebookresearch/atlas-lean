/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MappingConePrimitivePositiveBoundary
public import MathlibExt.CategoryTheory.Abelian.Ext.OriginalExtBoundaryAugmentation

/-!
# Primitive cochain boundaries and original all-degree Yoneda augmentation

An actual short-complex map transports the native derived triangle boundary of a
primitive cone cocycle. The proof uses the same original cochain sequence, the
native cone lift and the native triangle naturality equation.

For a short exact sequence in an abelian category, every positive-degree Yoneda
product with its original Ext-one class has the same augmentation characteristic.
The input is an actual map from its single complex to a short exact cochain
sequence. No connecting comparison, model Iso or canonical derived-reader square
is assumed. Identifying the original natural-number horseshoe model readers with
these integer cochain primitives remains a separate step.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

universe u v w

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

private lemma primitiveBoundary_map_postcomp
    {K L M : CochainComplex C ℤ} (n : ℤ) (c : Cocycle K L n) (f : L ⟶ M) :
    ShiftedHom.map (Cocycle.equivHomShift.symm (c.postcomp f)) DerivedCategory.Q =
      ShiftedHom.comp (ShiftedHom.map (Cocycle.equivHomShift.symm c) DerivedCategory.Q)
        (ShiftedHom.mk₀ 0 rfl (DerivedCategory.Q.map f)) (zero_add n) := by
  have h := (ShiftedHom.comp_mk₀ (Cocycle.equivHomShift.symm c) 0 rfl f).trans
    (Cocycle.equivHomShift_symm_postcomp c f).symm
  simpa only [ShiftedHom.map_comp, ShiftedHom.map_mk₀] using
    (congrArg (fun x => ShiftedHom.map x DerivedCategory.Q) h).symm

/-- **An actual sequence map transports the positive primitive boundary.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and
$\mathrm{HasDerivedCategory}^{w}\ C$. Let $E,E'$ be short exact sequences of
integer cochain complexes and $\varphi:E\to E'$ an actual short-complex map.
For $K\in\operatorname{Cochain}(C,\mathbb Z)$ and $n\in\mathbb Z$, take
$c_1\in Z^{n+1}\operatorname{Hom}(K,E_1)$,
$c_2\in\operatorname{Hom}^{n}(K,E_2)$ and
$c_3\in Z^{n}\operatorname{Hom}(K,E_3)$ with
$d(c_2)=c_1;E.f$ and $c_2;E.g=c_3$.
Write $Q$ for native localization, $\partial_{E'}$ for its native triangle
boundary and $\widehat c$ for the native cocycle-to-shifted-morphism reader
followed by $Q$. In native shifted composition $\star$, one has
$\widehat{c_3;\varphi_3}\star\partial_{E'}=\widehat{c_1;\varphi_1}$,
as maps $QK\to Q(E'_1)[n+1]$. Each $c_i;\varphi_i$ is actual cocycle postcomposition.

Source: derived here. -/
lemma mappingConePrimitive_derived_boundary_naturality
    (E E' : ShortComplex (CochainComplex C ℤ)) (hE : E.ShortExact)
    (hE' : E'.ShortExact) (φ : E ⟶ E') {K : CochainComplex C ℤ} (n : ℤ)
    (c₁ : Cocycle K E.X₁ (n + 1)) (c₂ : Cochain K E.X₂ n) (c₃ : Cocycle K E.X₃ n)
    (hδ : δ n (n + 1) c₂ = c₁.1.comp (Cochain.ofHom E.f) (add_zero (n + 1)))
    (hg : c₂.comp (Cochain.ofHom E.g) (add_zero n) = c₃.1) :
    ShiftedHom.comp
      (ShiftedHom.map (Cocycle.equivHomShift.symm (c₃.postcomp φ.τ₃)) DerivedCategory.Q)
      (DerivedCategory.triangleOfSESδ hE') (by omega) =
    ShiftedHom.map (Cocycle.equivHomShift.symm (c₁.postcomp φ.τ₁)) DerivedCategory.Q := by
  let Q := DerivedCategory.Q (C := C)
  let x₃ := ShiftedHom.map (Cocycle.equivHomShift.symm c₃) Q
  let x₁ := ShiftedHom.map (Cocycle.equivHomShift.symm c₁) Q
  let p₃ := Q.map φ.τ₃
  let p₁ := Q.map φ.τ₁
  let d := DerivedCategory.triangleOfSESδ hE
  let d' := DerivedCategory.triangleOfSESδ hE'
  have hb : ShiftedHom.comp x₃ d (by omega) = x₁ :=
    mappingConePrimitive_derived_positive_boundary E hE n c₁ c₂ c₃ hδ hg
  have hd : ShiftedHom.comp (ShiftedHom.mk₀ 0 rfl p₃) d' (add_zero 1) =
      ShiftedHom.comp d (ShiftedHom.mk₀ 0 rfl p₁) (zero_add 1) := by
    symm
    simpa only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀] using
      DerivedCategory.triangleOfSESδ_naturality hE hE' φ
  rw [primitiveBoundary_map_postcomp n c₃ φ.τ₃,
    primitiveBoundary_map_postcomp (n + 1) c₁ φ.τ₁]
  change ShiftedHom.comp (ShiftedHom.comp x₃ (ShiftedHom.mk₀ 0 rfl p₃) (zero_add n))
    d' (by omega) = ShiftedHom.comp x₁ (ShiftedHom.mk₀ 0 rfl p₁) (zero_add (n + 1))
  calc
    _ = ShiftedHom.comp x₃
        (ShiftedHom.comp (ShiftedHom.mk₀ 0 rfl p₃) d' (add_zero 1)) (by omega) :=
      ShiftedHom.comp_assoc _ _ _ (by omega) (by omega) (by omega)
    _ = ShiftedHom.comp x₃
        (ShiftedHom.comp d (ShiftedHom.mk₀ 0 rfl p₁) (zero_add 1)) (by omega) := by rw [hd]
    _ = ShiftedHom.comp (ShiftedHom.comp x₃ d (by omega))
        (ShiftedHom.mk₀ 0 rfl p₁) (zero_add (n + 1)) :=
      (ShiftedHom.comp_assoc _ _ _ (by omega) (by omega) (by omega)).symm
    _ = _ := by rw [hb]

end CochainComplex

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasExt.{v} C] [HasDerivedCategory.{w} C]

private lemma originalAugmentation_shifted_boundary
    {S : ShortComplex C} (hS : S.ShortExact)
    {E : ShortComplex (CochainComplex C ℤ)} (hE : E.ShortExact)
    (a : S.map (HomologicalComplex.single C (.up ℤ) 0) ⟶ E) :
    ShiftedHom.comp hS.extClass.hom
        (ShiftedHom.mk₀ 0 rfl (DerivedCategory.Q.map a.τ₁)) (zero_add 1) =
      ShiftedHom.comp (ShiftedHom.mk₀ 0 rfl (DerivedCategory.Q.map a.τ₃))
        (DerivedCategory.triangleOfSESδ hE) (add_zero 1) := by
  simpa only [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] using
    originalExtBoundary_augmentation hS hE a

/-- **All-degree original Yoneda products retain the actual augmentation boundary.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasExt}^{v}\ C$ and $\mathrm{HasDerivedCategory}^{w}\ C$.
Let $S$ be short exact in $C$, $E$ short exact in integer cochain complexes,
and $a:S[0]\to E$ an actual short-complex map, where $S[0]$ is the native
degree-zero single complex. For $T:C$, $n:\mathbb N$ and
$\xi\in\operatorname{Ext}^{n}(T,S_3)$, write $[S]$ for the original native Ext-one
class, $Q$ for native localization, $u_i=Q(a_i)$ and $\partial_E$ for the native
triangle boundary. In native shifted composition $\star$, one has
$(\xi\cdot[S]).\mathrm{hom}\star u_1
=(\xi.\mathrm{hom}\star u_3)\star\partial_E$,
as maps $Q(T[0])\to Q(E_1)[n+1]$. The Yoneda product and all integer degree
equalities are the native ones. No model or connecting characteristic is an input.

Source: derived here. -/
lemma originalExtBoundary_augmentation_allDegrees
    {S : ShortComplex C} (hS : S.ShortExact)
    {E : ShortComplex (CochainComplex C ℤ)} (hE : E.ShortExact)
    (a : S.map (HomologicalComplex.single C (.up ℤ) 0) ⟶ E)
    {T : C} (n : ℕ) (ξ : Ext T S.X₃ n) :
    ShiftedHom.comp ((ξ.comp hS.extClass rfl).hom)
        (ShiftedHom.mk₀ 0 rfl (DerivedCategory.Q.map a.τ₁)) (by omega) =
      ShiftedHom.comp
        (ShiftedHom.comp ξ.hom (ShiftedHom.mk₀ 0 rfl (DerivedCategory.Q.map a.τ₃))
          (zero_add (n : ℤ)))
        (DerivedCategory.triangleOfSESδ hE) (by omega) := by
  rw [Ext.comp_hom]
  have hd := originalAugmentation_shifted_boundary hS hE a
  calc
    _ = ShiftedHom.comp ξ.hom
        (ShiftedHom.comp hS.extClass.hom
          (ShiftedHom.mk₀ 0 rfl (DerivedCategory.Q.map a.τ₁)) (zero_add 1)) (by omega) :=
      ShiftedHom.comp_assoc _ _ _ (by omega) (by omega) (by omega)
    _ = ShiftedHom.comp ξ.hom
        (ShiftedHom.comp (ShiftedHom.mk₀ 0 rfl (DerivedCategory.Q.map a.τ₃))
          (DerivedCategory.triangleOfSESδ hE) (add_zero 1)) (by omega) := by rw [hd]
    _ = _ := (ShiftedHom.comp_assoc _ _ _ (by omega) (by omega) (by omega)).symm

end CategoryTheory.Abelian
