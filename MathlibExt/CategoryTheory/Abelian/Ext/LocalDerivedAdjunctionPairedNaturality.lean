/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.LocalMappedProjectiveAdjunction

/-!
**Paired source and coefficient naturality of the locally derived adjunction.**

Fix an additive adjunction $F\dashv G$ and supplied projective resolutions
of $X,X'$ whose actual mapped complexes have projective terms and quasi-isomorphic
augmentations. For an augmented comparison $\phi$ over $g:X\to X'$ and a
coefficient map $h:Y\to Y'$, the local Ext adjunction respects both inputs together.

The two routes use the original native Yoneda degree-zero source and coefficient
maps. The source comparison and coefficient transformation can both be noninvertible,
and no global exactness or desired comparison-isomorphism premise is added.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Adjunction

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive]
  (adj : F ⊣ G) {X X' : C} (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
  (hP : ∀ i : ℕ, Projective (F.obj (P.complex.X i)))
  (hP' : ∀ i : ℕ, Projective (F.obj (P'.complex.X i)))
  (hπ : HomologicalComplex.QuasiIso (ProjectiveResolution.localMappedAugmentation F P))
  (hπ' : HomologicalComplex.QuasiIso (ProjectiveResolution.localMappedAugmentation F P'))

/-- **The paired native Ext square under a local mapped-model adjunction.**

For $\phi:P\to P'$ over $g:X\to X'$, $h:Y\to Y'$ and
$e\in\operatorname{Ext}^n_D(F(X'),Y)$, applying both endpoint maps before the
local Ext adjunction agrees with applying $g$ and $G(h)$ after it.
The comparison uses the two actual locally mapped models.

Source: derived here.
-/
theorem extAddEquivOfLocalMappedResolution_paired
    {g : X ⟶ X'} (φ : ProjectiveResolution.Hom P P' g)
    {Y Y' : D} (h : Y ⟶ Y') (n : ℕ) (e : Ext.{wD} (F.obj X') Y n) :
    adj.extAddEquivOfLocalMappedResolution P hP hπ Y' n
        ((Ext.mk₀ (F.map g)).comp (e.comp (Ext.mk₀ h) (add_zero n)) (zero_add n)) =
      (Ext.mk₀ g).comp
        ((adj.extAddEquivOfLocalMappedResolution P' hP' hπ' Y n e).comp
          (Ext.mk₀ (G.map h)) (add_zero n)) (zero_add n) := by
  rw [extAddEquivOfLocalMappedResolution_source adj P hP hπ P' hP' hπ' φ,
    extAddEquivOfLocalMappedResolution_coefficient]

/-- **The inverse paired native Ext square.**

For the same actual supplied source comparison and coefficient map, the inverse
local Ext adjunction respects paired Yoneda pullback by $g$ and postcomposition by $G(h)$.
The target route uses $F(g)$ and $h$ without assuming either map invertible.

Source: derived here.
-/
theorem extAddEquivOfLocalMappedResolution_symm_paired
    {g : X ⟶ X'} (φ : ProjectiveResolution.Hom P P' g)
    {Y Y' : D} (h : Y ⟶ Y') (n : ℕ) (e : Ext.{wC} X' (G.obj Y) n) :
    (adj.extAddEquivOfLocalMappedResolution P hP hπ Y' n).symm
        ((Ext.mk₀ g).comp (e.comp (Ext.mk₀ (G.map h)) (add_zero n)) (zero_add n)) =
      (Ext.mk₀ (F.map g)).comp
        (((adj.extAddEquivOfLocalMappedResolution P' hP' hπ' Y n).symm e).comp
          (Ext.mk₀ h) (add_zero n)) (zero_add n) := by
  apply (adj.extAddEquivOfLocalMappedResolution P hP hπ Y' n).injective
  rw [AddEquiv.apply_symm_apply,
    extAddEquivOfLocalMappedResolution_paired adj P P' hP hP' hπ hπ' φ,
    AddEquiv.apply_symm_apply]

/-- **Ordered composition of two paired local Ext squares.**

Let $\phi:P\to P'$ and $\psi:P'\to P''$ lie over $g:X\to X'$
and $k:X'\to X''$, with local mapped-model data for all three resolutions.
For $h:Y\to Y'$ and $l:Y'\to Y''$, first pull back by $F(k)$ and
postcompose by $h$, then pull back by $F(g)$ and postcompose by $l$.
The local Ext image is the paired operation with source $k\circ g$ and
coefficient $G(l\circ h)$. No source or coefficient map must be invertible.

Source: derived here.
-/
theorem extAddEquivOfLocalMappedResolution_paired_comp
    {X'' : C} (P'' : ProjectiveResolution X'')
    (hP'' : ∀ i : ℕ, Projective (F.obj (P''.complex.X i)))
    (hπ'' : HomologicalComplex.QuasiIso (ProjectiveResolution.localMappedAugmentation F P''))
    {g : X ⟶ X'} (φ : ProjectiveResolution.Hom P P' g)
    {k : X' ⟶ X''} (ψ : ProjectiveResolution.Hom P' P'' k)
    {Y Y' Y'' : D} (h : Y ⟶ Y') (l : Y' ⟶ Y'') (n : ℕ)
    (e : Ext.{wD} (F.obj X'') Y n) :
    adj.extAddEquivOfLocalMappedResolution P hP hπ Y'' n
        ((Ext.mk₀ (F.map g)).comp
          (((Ext.mk₀ (F.map k)).comp
            (e.comp (Ext.mk₀ h) (add_zero n)) (zero_add n)).comp
              (Ext.mk₀ l) (add_zero n)) (zero_add n)) =
      (Ext.mk₀ (g ≫ k)).comp
        ((adj.extAddEquivOfLocalMappedResolution P'' hP'' hπ'' Y n e).comp
          (Ext.mk₀ (G.map (h ≫ l))) (add_zero n)) (zero_add n) := by
  rw [extAddEquivOfLocalMappedResolution_paired adj P P' hP hP' hπ hπ' φ,
    extAddEquivOfLocalMappedResolution_paired adj P' P'' hP' hP'' hπ' hπ'' ψ]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀_assoc, Functor.map_comp]

/-- **Inverse transport of an ordered pair of source and coefficient operations.**

For the same three supplied local models, source maps $g,k$ and
coefficient maps $h,l$, the inverse local Ext comparison carries the
combined operation by $k\circ g$ and $G(l\circ h)$ to the ordered two
native target operations. The statement preserves both input orders.

Source: derived here.
-/
theorem extAddEquivOfLocalMappedResolution_symm_paired_comp
    {X'' : C} (P'' : ProjectiveResolution X'')
    (hP'' : ∀ i : ℕ, Projective (F.obj (P''.complex.X i)))
    (hπ'' : HomologicalComplex.QuasiIso (ProjectiveResolution.localMappedAugmentation F P''))
    {g : X ⟶ X'} (φ : ProjectiveResolution.Hom P P' g)
    {k : X' ⟶ X''} (ψ : ProjectiveResolution.Hom P' P'' k)
    {Y Y' Y'' : D} (h : Y ⟶ Y') (l : Y' ⟶ Y'') (n : ℕ)
    (e : Ext.{wC} X'' (G.obj Y) n) :
    (adj.extAddEquivOfLocalMappedResolution P hP hπ Y'' n).symm
        ((Ext.mk₀ (g ≫ k)).comp
          (e.comp (Ext.mk₀ (G.map (h ≫ l))) (add_zero n)) (zero_add n)) =
      (Ext.mk₀ (F.map g)).comp
        (((Ext.mk₀ (F.map k)).comp
          (((adj.extAddEquivOfLocalMappedResolution P'' hP'' hπ'' Y n).symm e).comp
            (Ext.mk₀ h) (add_zero n)) (zero_add n)).comp
              (Ext.mk₀ l) (add_zero n)) (zero_add n) := by
  apply (adj.extAddEquivOfLocalMappedResolution P hP hπ Y'' n).injective
  rw [AddEquiv.apply_symm_apply,
    extAddEquivOfLocalMappedResolution_paired_comp adj P P' hP hP' hπ hπ'
      P'' hP'' hπ'' φ ψ, AddEquiv.apply_symm_apply]

end CategoryTheory.Adjunction
