/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Author: @toskua
/-
Adapted from
`SyntheticGeometry/DifferentialCohesive/RelativeAdjunction.lean`
in SyntheticGeometry (Apache License 2.0). Original author: @toskua.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Logic.Embedding.Basic

/-!
# Transposition between a chosen pushout and pullback

At fixed `X` and `Y`, two outer Hom equivalences and an injective central
transpose give a bijection between compatible pairs of legs:
`(a₁, a₂)` with `f₁ ≫ a₁ = f₂ ≫ a₂`, and `(b₁, b₂)` with
`b₁ ≫ g₁ = b₂ ≫ g₂`. The two mate equations give forward compatibility;
central injectivity gives inverse compatibility. Central surjectivity is not needed.

The supplied pushout and pullback universal properties turn this restricted
bijection into `(P ⟶ Y) ≃ (X ⟶ Q)`. The categories, their universes and the
chosen square vertices and legs are arbitrary. Naturality is additional data,
as in `PushoutPullbackFunctor`.
-/

@[expose] public section

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction.PushoutPullback

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {A₀ A₁ A₂ P : D} {B₀ B₁ B₂ Q : C}
  (f₁ : A₀ ⟶ A₁) (f₂ : A₀ ⟶ A₂) (g₁ : B₁ ⟶ B₀) (g₂ : B₂ ⟶ B₀)
  (X : C) (Y : D)

/-- At fixed `X` and `Y`, two outer Hom equivalences and an injective central transpose
satisfy `trans₀ (f₁ ≫ h) = equiv₁ h ≫ g₁` and
`trans₀ (f₂ ≫ h) = equiv₂ h ≫ g₂`. No naturality of these functions is assumed. -/
structure HomCompatibility where
  /-- The injective transpose at the common span source and common cospan target. -/
  trans₀ : (A₀ ⟶ Y) ↪ (X ⟶ B₀)
  /-- The equivalence at the first pair of endpoints. -/
  equiv₁ : (A₁ ⟶ Y) ≃ (X ⟶ B₁)
  /-- The equivalence at the second pair of endpoints. -/
  equiv₂ : (A₂ ⟶ Y) ≃ (X ⟶ B₂)
  /-- The first span and cospan maps transpose compatibly. -/
  mate₁ : ∀ h : A₁ ⟶ Y, trans₀ (f₁ ≫ h) = equiv₁ h ≫ g₁
  /-- The second span and cospan maps transpose compatibly. -/
  mate₂ : ∀ h : A₂ ⟶ Y, trans₀ (f₂ ≫ h) = equiv₂ h ≫ g₂

variable {f₁ f₂ g₁ g₂ X Y}
  (s : HomCompatibility f₁ f₂ g₁ g₂ X Y)
  {inl : A₁ ⟶ P} {inr : A₂ ⟶ P} {fst : Q ⟶ B₁} {snd : Q ⟶ B₂}
  (hP : IsPushout f₁ f₂ inl inr) (hQ : IsPullback fst snd g₁ g₂)

/-- The equivalence `(P ⟶ Y) ≃ (X ⟶ Q)` sends `h` to the pullback lift of
`(s.equiv₁ (inl ≫ h), s.equiv₂ (inr ≫ h))`. Its inverse sends `k` to the pushout
descendant of `(s.equiv₁.symm (k ≫ fst), s.equiv₂.symm (k ≫ snd))`. -/
def HomCompatibility.homEquiv : (P ⟶ Y) ≃ (X ⟶ Q) where
  toFun h := hQ.lift (s.equiv₁ (inl ≫ h)) (s.equiv₂ (inr ≫ h)) (by
    rw [← s.mate₁, ← s.mate₂]
    exact congrArg s.trans₀ (by rw [← Category.assoc, hP.w, Category.assoc]))
  invFun k := hP.desc (s.equiv₁.symm (k ≫ fst)) (s.equiv₂.symm (k ≫ snd)) (by
    apply s.trans₀.injective
    rw [s.mate₁, s.mate₂, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [Category.assoc, hQ.w, Category.assoc])
  left_inv h := by
    apply hP.hom_ext
    · simp only [IsPushout.inl_desc, IsPullback.lift_fst, Equiv.symm_apply_apply]
    · simp only [IsPushout.inr_desc, IsPullback.lift_snd, Equiv.symm_apply_apply]
  right_inv k := by
    apply hQ.hom_ext
    · simp only [IsPullback.lift_fst, IsPushout.inl_desc, Equiv.apply_symm_apply]
    · simp only [IsPullback.lift_snd, IsPushout.inr_desc, Equiv.apply_symm_apply]

/-- The first projection satisfies
`s.homEquiv hP hQ h ≫ fst = s.equiv₁ (inl ≫ h)`. -/
@[reassoc (attr := simp)]
theorem HomCompatibility.homEquiv_fst (h : P ⟶ Y) :
    s.homEquiv hP hQ h ≫ fst = s.equiv₁ (inl ≫ h) :=
  hQ.lift_fst _ _ _

/-- The second projection satisfies
`s.homEquiv hP hQ h ≫ snd = s.equiv₂ (inr ≫ h)`. -/
@[reassoc (attr := simp)]
theorem HomCompatibility.homEquiv_snd (h : P ⟶ Y) :
    s.homEquiv hP hQ h ≫ snd = s.equiv₂ (inr ≫ h) :=
  hQ.lift_snd _ _ _

/-- The first inverse leg satisfies
`inl ≫ (s.homEquiv hP hQ).symm k = s.equiv₁.symm (k ≫ fst)`. -/
@[reassoc (attr := simp)]
theorem HomCompatibility.inl_homEquiv_symm (k : X ⟶ Q) :
    inl ≫ (s.homEquiv hP hQ).symm k = s.equiv₁.symm (k ≫ fst) :=
  hP.inl_desc _ _ _

/-- The second inverse leg satisfies
`inr ≫ (s.homEquiv hP hQ).symm k = s.equiv₂.symm (k ≫ snd)`. -/
@[reassoc (attr := simp)]
theorem HomCompatibility.inr_homEquiv_symm (k : X ⟶ Q) :
    inr ≫ (s.homEquiv hP hQ).symm k = s.equiv₂.symm (k ≫ snd) :=
  hP.inr_desc _ _ _

variable {P' : D} {Q' : C}
  {inl' : A₁ ⟶ P'} {inr' : A₂ ⟶ P'} {fst' : Q' ⟶ B₁} {snd' : Q' ⟶ B₂}
  (hP' : IsPushout f₁ f₂ inl' inr') (hQ' : IsPullback fst' snd' g₁ g₂)

/-- For comparisons preserving both square legs,
`s.homEquiv hP' hQ' h = s.homEquiv hP hQ (a ≫ h) ≫ b`. -/
theorem HomCompatibility.homEquiv_change_choice
    (a : P ⟶ P') (b : Q ⟶ Q')
    (ha₁ : inl ≫ a = inl') (ha₂ : inr ≫ a = inr')
    (hb₁ : b ≫ fst' = fst) (hb₂ : b ≫ snd' = snd) (h : P' ⟶ Y) :
    s.homEquiv hP' hQ' h = s.homEquiv hP hQ (a ≫ h) ≫ b := by
  apply hQ'.hom_ext
  · rw [HomCompatibility.homEquiv_fst, Category.assoc, hb₁,
      HomCompatibility.homEquiv_fst, ← Category.assoc, ha₁]
  · rw [HomCompatibility.homEquiv_snd, Category.assoc, hb₂,
      HomCompatibility.homEquiv_snd, ← Category.assoc, ha₂]

/-- For the same comparisons preserving the square legs,
`a ≫ (s.homEquiv hP' hQ').symm (k ≫ b) = (s.homEquiv hP hQ).symm k`. -/
theorem HomCompatibility.homEquiv_symm_change_choice
    (a : P ⟶ P') (b : Q ⟶ Q')
    (ha₁ : inl ≫ a = inl') (ha₂ : inr ≫ a = inr')
    (hb₁ : b ≫ fst' = fst) (hb₂ : b ≫ snd' = snd) (k : X ⟶ Q) :
    a ≫ (s.homEquiv hP' hQ').symm (k ≫ b) = (s.homEquiv hP hQ).symm k := by
  apply hP.hom_ext
  · rw [← Category.assoc, ha₁, HomCompatibility.inl_homEquiv_symm,
      Category.assoc, hb₁, HomCompatibility.inl_homEquiv_symm]
  · rw [← Category.assoc, ha₂, HomCompatibility.inr_homEquiv_symm,
      Category.assoc, hb₂, HomCompatibility.inr_homEquiv_symm]

end CategoryTheory.Adjunction.PushoutPullback
