/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ArrowDegreeShift
public import Mathlib.Algebra.Homology.ShortComplex.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# Arrow diagrams as extensions of their vertices

The arrow `f : A → B` itself is the middle term of a short exact sequence
`s1(B) → (A → B,f) → s0(A)`. The displayed middle diagram is identified,
by the actual pullback projections, with the pullback of the vertex
sequence along `s0(f)`. Its native Ext class decodes to `f` under the
degree-shift comparison. The coordinate is fixed by the actual connecting
map, with no chosen resolution or assumed comparison isomorphism.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups and their computation by resolutions
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComposableArrows Abelian

universe u v e e'

namespace CategoryTheory.ArrowVertex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A A' B B' : C}

/-- The literal inclusion of the target vertex into the arrow `f`. -/
def extensionInclusion (f : A ⟶ B) :
    (target C).obj B ⟶ ComposableArrows.mk₁ f :=
  ComposableArrows.homMk₁ 0 (𝟙 B) (by simp [target])

/-- The literal projection of the arrow `f` to its source vertex. -/
def extensionProjection (f : A ⟶ B) :
    ComposableArrows.mk₁ f ⟶ (source C).obj A :=
  ComposableArrows.homMk₁ (𝟙 A) 0 (by simp [source])

/-- The map of the arrow `f` to the identity arrow of its target. -/
def extensionToDiagonal (f : A ⟶ B) :
    ComposableArrows.mk₁ f ⟶ (diagonal C).obj B :=
  ComposableArrows.homMk₁ f (𝟙 B) (by simp)

/-- The short complex whose middle term is the given arrow. -/
def extensionSequence (f : A ⟶ B) : ShortComplex (Diagrams C) :=
  ShortComplex.mk (extensionInclusion f) (extensionProjection f) (by
    apply ComposableArrows.hom_ext₁ <;>
      simp [extensionInclusion, extensionProjection])

private theorem extension_pull_square (f : A ⟶ B) :
    extensionProjection f ≫ (source C).map f =
      extensionToDiagonal f ≫ (projection C).app B := by
  apply ComposableArrows.hom_ext₁ <;>
    simp [extensionProjection, extensionToDiagonal, source, projection]

private abbrev pulledSequence (f : A ⟶ B) :=
  (sequence C B).pull ((source C).map f)

private def extensionToPull (f : A ⟶ B) :
    ComposableArrows.mk₁ f ⟶ (pulledSequence f).X₂ :=
  pullback.lift (extensionProjection f) (extensionToDiagonal f)
    (extension_pull_square f)

private theorem extensionToPull_fst (f : A ⟶ B) :
    extensionToPull f ≫ pullback.fst ((source C).map f) ((projection C).app B) =
      extensionProjection f :=
  pullback.lift_fst _ _ _

private theorem extensionToPull_snd (f : A ⟶ B) :
    extensionToPull f ≫ pullback.snd ((source C).map f) ((projection C).app B) =
      extensionToDiagonal f :=
  pullback.lift_snd _ _ _

private def extensionFromPull (f : A ⟶ B) :
    (pulledSequence f).X₂ ⟶ ComposableArrows.mk₁ f :=
  ComposableArrows.homMk₁
    (pullback.fst ((source C).map f) ((projection C).app B)).app 0
    (pullback.snd ((source C).map f) ((projection C).app B)).app 1 (by
      have hn := (pullback.snd ((source C).map f) ((projection C).app B)).naturality
        (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
      have hp := NatTrans.congr_app
        (pullback.condition (f := (source C).map f)
          (g := (projection C).app B)) 0
      change (pulledSequence f).X₂.map' 0 1 ≫
        (pullback.snd ((source C).map f) ((projection C).app B)).app 1 =
        (pullback.snd ((source C).map f) ((projection C).app B)).app 0 ≫ 𝟙 B at hn
      change (pullback.fst ((source C).map f) ((projection C).app B)).app 0 ≫ f =
        (pullback.snd ((source C).map f) ((projection C).app B)).app 0 ≫ 𝟙 B at hp
      exact hn.trans hp.symm)

private theorem extensionFromPull_fst (f : A ⟶ B) :
    extensionFromPull f ≫ extensionProjection f =
      pullback.fst ((source C).map f) ((projection C).app B) := by
  apply ComposableArrows.hom_ext₁
  · change (pullback.fst ((source C).map f) ((projection C).app B)).app 0 ≫ 𝟙 A = _
    exact Category.comp_id _
  · exact (Limits.isZero_zero C).eq_of_tgt _ _

private theorem extensionFromPull_snd (f : A ⟶ B) :
    extensionFromPull f ≫ extensionToDiagonal f =
      pullback.snd ((source C).map f) ((projection C).app B) := by
  apply ComposableArrows.hom_ext₁
  · have h := NatTrans.congr_app
      (pullback.condition (f := (source C).map f) (g := (projection C).app B)) 0
    change (pullback.fst ((source C).map f) ((projection C).app B)).app 0 ≫ f = _
    change (pullback.fst ((source C).map f) ((projection C).app B)).app 0 ≫ f =
      (pullback.snd ((source C).map f) ((projection C).app B)).app 0 ≫ 𝟙 B at h
    simpa only [Category.comp_id] using h
  · change (pullback.snd ((source C).map f) ((projection C).app B)).app 1 ≫ 𝟙 B = _
    exact Category.comp_id _

private def extensionPullIso (f : A ⟶ B) :
    ComposableArrows.mk₁ f ≅ (pulledSequence f).X₂ where
  hom := extensionToPull f
  inv := extensionFromPull f
  hom_inv_id := by
    apply ComposableArrows.hom_ext₁
    · change (extensionToPull f ≫
        pullback.fst ((source C).map f) ((projection C).app B)).app 0 = 𝟙 A
      rw [extensionToPull_fst]
      rfl
    · change (extensionToPull f ≫
        pullback.snd ((source C).map f) ((projection C).app B)).app 1 = 𝟙 B
      rw [extensionToPull_snd]
      rfl
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, extensionToPull_fst, extensionFromPull_fst,
        Category.id_comp]
    · rw [Category.assoc, extensionToPull_snd, extensionFromPull_snd,
        Category.id_comp]

/-- The arrow extension is the actual pullback of the vertex sequence,
with identity maps on its two endpoints. -/
def extensionSequencePullIso (f : A ⟶ B) :
    extensionSequence f ≅ (sequence C B).pull ((source C).map f) :=
  ShortComplex.isoMk (Iso.refl _) (extensionPullIso f) (Iso.refl _) (by
    change (𝟙 _) ≫ pullback.lift 0 ((inclusion C).app B) _ =
      extensionInclusion f ≫ extensionToPull f
    rw [Category.id_comp]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, extensionToPull_fst]
      apply ComposableArrows.hom_ext₁ <;>
        simp [extensionInclusion, extensionProjection]
    · rw [pullback.lift_snd, Category.assoc, extensionToPull_snd]
      apply ComposableArrows.hom_ext₁ <;>
        simp [extensionInclusion, extensionToDiagonal, inclusion]) (by
    change extensionToPull f ≫ pullback.fst _ _ = extensionProjection f ≫ 𝟙 _
    simpa only [Category.comp_id] using extensionToPull_fst f)

/-- Every arrow yields a short exact sequence of its two vertex diagrams. -/
theorem extensionSequence_shortExact (f : A ⟶ B) : (extensionSequence f).ShortExact :=
  ShortComplex.shortExact_of_iso (extensionSequencePullIso f).symm
    ((sequence_shortExact C B).pull ((source C).map f))

/-- The actual arrow extension maps to the vertex sequence by `f` on the
source and the identity on the target. -/
def extensionToVertexSequence (f : A ⟶ B) :
    extensionSequence f ⟶ sequence C B where
  τ₁ := 𝟙 _
  τ₂ := extensionToDiagonal f
  τ₃ := (source C).map f
  comm₁₂ := by
    apply ComposableArrows.hom_ext₁ <;>
      simp [extensionSequence, extensionToDiagonal, extensionInclusion, inclusion]
  comm₂₃ := (extension_pull_square f).symm

/-- A commuting square of arrows gives the literal endpoint map of their
short exact sequences. -/
def extensionSequenceMap (f : A ⟶ B) (f' : A' ⟶ B')
    (g : A ⟶ A') (h : B ⟶ B') (w : f ≫ h = g ≫ f') :
    extensionSequence f ⟶ extensionSequence f' where
  τ₁ := (target C).map h
  τ₂ := ComposableArrows.homMk₁ g h w
  τ₃ := (source C).map g
  comm₁₂ := by
    apply ComposableArrows.hom_ext₁ <;>
      simp [extensionSequence, extensionInclusion, target]
  comm₂₃ := by
    apply ComposableArrows.hom_ext₁ <;>
      simp [extensionSequence, extensionProjection, source]

/-- A section of the arrow-extension projection forces the actual arrow
to vanish. The obstruction is the section's naturality square. -/
theorem eq_zero_of_extensionSection (f : A ⟶ B)
    (s : (source C).obj A ⟶ ComposableArrows.mk₁ f)
    (hs : s ≫ extensionProjection f = 𝟙 _) : f = 0 := by
  have h₀ := NatTrans.congr_app hs 0
  change s.app 0 ≫ 𝟙 A = 𝟙 A at h₀
  have hs₀ : s.app 0 = 𝟙 A := by simpa only [Category.comp_id] using h₀
  have hn := s.naturality (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  change (0 : A ⟶ 0) ≫ s.app 1 = s.app 0 ≫ f at hn
  simpa only [zero_comp, hs₀, Category.id_comp] using hn.symm

section Ext

variable [HasExt.{e} C] [HasExt.{e'} (Diagrams C)]

/-- The native Ext class of the literal arrow extension. -/
def extensionClass (f : A ⟶ B) :
    Ext.{e'} ((source C).obj A) ((target C).obj B) 1 :=
  (extensionSequence_shortExact f).extClass

theorem extensionClass_eq_connecting (f : A ⟶ B) :
    extensionClass f = connecting A B 0 (Ext.mk₀ ((source C).map f)) := by
  have h := ShortComplex.ShortExact.extClass_naturality
    (extensionSequence_shortExact f) (sequence_shortExact C B)
    (extensionToVertexSequence f)
  simpa only [extensionToVertexSequence, Ext.comp_mk₀_id, extensionClass,
    connecting] using h

private theorem baseSourceExtEquiv_mk₀ (f : A ⟶ B) :
    baseSourceExtEquiv A B 0 (Ext.mk₀ f) = Ext.mk₀ ((source C).map f) := by
  change (evalSourceAdjunction C).extEquiv (Ext.mk₀ f) = _
  rw [Adjunction.extEquiv_mk₀]
  simpa only [evalSourceAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The arrow extension is the inverse degree shift of its actual arrow. -/
theorem extensionClass_eq_degreeShiftEquiv_symm (f : A ⟶ B) :
    extensionClass f = (degreeShiftEquiv A B 0).symm (Ext.mk₀ f) := by
  rw [extensionClass_eq_connecting]
  change connecting A B 0 (Ext.mk₀ ((source C).map f)) =
    connecting A B 0 (baseSourceExtEquiv A B 0 (Ext.mk₀ f))
  rw [baseSourceExtEquiv_mk₀]

/-- The actual extension class decodes to its arrow, fixing the boundary sign. -/
theorem degreeShiftEquiv_extensionClass (f : A ⟶ B) :
    degreeShiftEquiv A B 0 (extensionClass f) = Ext.mk₀ f := by
  rw [extensionClass_eq_degreeShiftEquiv_symm, AddEquiv.apply_symm_apply]

/-- An arrow has zero extension class exactly when the arrow itself is zero. -/
theorem extensionClass_eq_zero_iff (f : A ⟶ B) : extensionClass f = 0 ↔ f = 0 := by
  rw [extensionClass_eq_degreeShiftEquiv_symm, map_eq_zero_iff, Ext.mk₀_eq_zero_iff]

/-- The actual extension classes respect an arbitrary commuting square of
source and coefficient maps. -/
theorem extensionClass_naturality (f : A ⟶ B) (f' : A' ⟶ B')
    (g : A ⟶ A') (h : B ⟶ B') (w : f ≫ h = g ≫ f') :
    (extensionClass f).comp (Ext.mk₀ ((target C).map h)) (add_zero 1) =
      (Ext.mk₀ ((source C).map g)).comp (extensionClass f') (zero_add 1) :=
  ShortComplex.ShortExact.extClass_naturality
    (extensionSequence_shortExact f) (extensionSequence_shortExact f')
    (extensionSequenceMap f f' g h w)

end Ext

end CategoryTheory.ArrowVertex
