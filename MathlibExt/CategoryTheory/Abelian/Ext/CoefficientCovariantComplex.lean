/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientCovariantWindow

/-!
# The three local complexes of a coefficient Ext window

The supplied short exact sequence earns the zero composites in the three
local mixed quotient complexes. Changing the sequence uses an actual
short-complex morphism and native naturality of its Ext class. Extending a
coefficient cospan uses its actual next coefficient transformation; the
five-arrow map includes the native connecting map in every degree.

These are complexes and maps, without an unconditional quotient-exactness
claim. Their exactness is proved under the earned source hypotheses in the
projective-source construction.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian ComposableArrows

universe uC vC uD vD eC eD

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (α : F ⟶ G) (X : C) {S T : ShortComplex C}

/-- The homogeneous local complex at the middle term of the actual sequence. -/
def covariantMixedMiddle (S : ShortComplex C) (n : ℕ) : ShortComplex AddCommGrpCat.{eD} :=
  ShortComplex.mk
    (AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) (Ext.mk₀ S.f) (add_zero n)))
    (AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) (Ext.mk₀ S.g) (add_zero n))) (by
      apply AddCommGrpCat.ext
      intro q
      refine QuotientAddGroup.induction_on q (fun z => ?_)
      rw [postFromSourceMixed_mk, postFromSourceMixed_mk,
        Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
        Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
        ← G.map_comp, S.zero, G.map_zero, Ext.mk₀_zero, Ext.comp_zero]
      rfl)

/-- The local complex entering the native connecting map. -/
def covariantMixedBeforeBoundary (hS : S.ShortExact) (n m : ℕ) (h : n + 1 = m) :
    ShortComplex AddCommGrpCat.{eD} :=
  ShortComplex.mk
    (AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) (Ext.mk₀ S.g) (add_zero n)))
    (AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) hS.extClass h)) (by
      apply AddCommGrpCat.ext
      intro q
      refine QuotientAddGroup.induction_on q (fun z => ?_)
      rw [postFromSourceMixed_mk, postFromSourceMixed_mk,
        Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass,
        Ext.comp_assoc_of_second_deg_zero, (hS.map_of_exact G).comp_extClass,
        Ext.comp_zero]
      rfl)

/-- The local complex leaving the native connecting map. -/
def covariantMixedAfterBoundary (hS : S.ShortExact) (n m : ℕ) (h : n + 1 = m) :
    ShortComplex AddCommGrpCat.{eD} :=
  ShortComplex.mk
    (AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) hS.extClass h))
    (AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) (Ext.mk₀ S.f) (add_zero m))) (by
      apply AddCommGrpCat.ext
      intro q
      refine QuotientAddGroup.induction_on q (fun z => ?_)
      rw [postFromSourceMixed_mk, postFromSourceMixed_mk,
        Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_mk₀,
        Ext.comp_assoc_of_third_deg_zero, (hS.map_of_exact G).extClass_comp,
        Ext.comp_zero]
      rfl)

private theorem post_ladder {A B B' Z : C} {n d e m : ℕ}
    (u : Ext.{eC} A B d) (v : Ext.{eC} B Z e)
    (u' : Ext.{eC} A B' e) (v' : Ext.{eC} B' Z d)
    (hd : n + d + e = m) (he : n + e + d = m)
    (huv : u.comp v rfl = u'.comp v' (Nat.add_comm e d)) :
    AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) u (n := n) rfl) ≫
        AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) v (n := n + d) hd) =
      AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) u' (n := n) rfl) ≫
        AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) v' (n := n + e) he) := by
  apply AddCommGrpCat.ext
  intro q
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  simp only [postFromSourceMixed_mk]
  apply congrArg (fun a => (a : MixedCokernel α X Z m))
  rw [Ext.comp_assoc z (u.mapExactFunctor G) (v.mapExactFunctor G) rfl rfl hd,
    Ext.comp_assoc z (u'.mapExactFunctor G) (v'.mapExactFunctor G)
      rfl (Nat.add_comm e d) he,
    ← Ext.mapExactFunctor_comp, ← Ext.mapExactFunctor_comp, huv]

/-- An actual row morphism maps the homogeneous quotient complex. -/
def covariantMixedMiddleMap (φ : S ⟶ T) (n : ℕ) :
    covariantMixedMiddle α X S n ⟶ covariantMixedMiddle α X T n where
  τ₁ := AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) (Ext.mk₀ φ.τ₁) (add_zero n))
  τ₂ := AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) (Ext.mk₀ φ.τ₂) (add_zero n))
  τ₃ := AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) (Ext.mk₀ φ.τ₃) (add_zero n))
  comm₁₂ := by
    simpa only [Nat.add_zero, Ext.mk₀_comp_mk₀] using
      post_ladder α X (Ext.mk₀ φ.τ₁) (Ext.mk₀ T.f) (Ext.mk₀ S.f) (Ext.mk₀ φ.τ₂)
        (by simp) (by simp) (by rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, φ.comm₁₂])
  comm₂₃ := by
    simpa only [Nat.add_zero, Ext.mk₀_comp_mk₀] using
      post_ladder α X (Ext.mk₀ φ.τ₂) (Ext.mk₀ T.g) (Ext.mk₀ S.g) (Ext.mk₀ φ.τ₃)
        (by simp) (by simp) (by rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, φ.comm₂₃])

/-- The boundary ladder is earned from native naturality of the two supplied short exact sequences. -/
theorem covariantMixedBoundary_row_naturality (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S ⟶ T) (n m : ℕ) (h : n + 1 = m) :
    AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) hS.extClass h) ≫
        AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) (Ext.mk₀ φ.τ₁) (add_zero m)) =
      AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) (Ext.mk₀ φ.τ₃) (add_zero n)) ≫
        AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) hT.extClass h) := by
  apply AddCommGrpCat.ext
  intro q
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  simp only [postFromSourceMixed_mk]
  apply congrArg (fun a => (a : MixedCokernel α X T.X₁ m))
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    ← Ext.mapExactFunctor_comp, ← Ext.mapExactFunctor_comp,
    hS.extClass_naturality hT φ]

private theorem extendRight_window_square (β : G ⟶ H) {Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m) :
    AddCommGrpCat.ofHom (postFromSourceMixed α (X := X) γ h) ≫
        AddCommGrpCat.ofHom (extendRight α β X Z m) =
      AddCommGrpCat.ofHom (extendRight α β X Y n) ≫
        AddCommGrpCat.ofHom (postFromSourceMixed (α ≫ β) (X := X) γ h) := by
  apply AddCommGrpCat.ext
  intro q
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  simp only [postFromSourceMixed_mk, extendRight_mk]
  apply congrArg (fun a => (a : MixedCokernel (α ≫ β) X Z m))
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mapExactFunctor_comp_mk₀_natTransApp γ β]

/-- A second coefficient transformation extends the whole covariant window and its actual connecting map. -/
def covariantMixedWindowExtendRight (hS : S.ShortExact) (β : G ⟶ H)
    (n m : ℕ) (h : n + 1 = m) :
    covariantMixedWindow hS X α n m h ⟶ covariantMixedWindow hS X (α ≫ β) n m h :=
  homMk₅ (AddCommGrpCat.ofHom (extendRight α β X S.X₁ n))
    (AddCommGrpCat.ofHom (extendRight α β X S.X₂ n))
    (AddCommGrpCat.ofHom (extendRight α β X S.X₃ n))
    (AddCommGrpCat.ofHom (extendRight α β X S.X₁ m))
    (AddCommGrpCat.ofHom (extendRight α β X S.X₂ m))
    (AddCommGrpCat.ofHom (extendRight α β X S.X₃ m))
    (extendRight_window_square α X β (Ext.mk₀ S.f) (add_zero n))
    (extendRight_window_square α X β (Ext.mk₀ S.g) (add_zero n))
    (extendRight_window_square α X β hS.extClass h)
    (extendRight_window_square α X β (Ext.mk₀ S.f) (add_zero m))
    (extendRight_window_square α X β (Ext.mk₀ S.g) (add_zero m))

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
