/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarMorphismSplitEpi

/-! Splittings of a single evaluated bar component detect splittings of the carrier arrow.
The recovered section or retraction need not be an algebra morphism. -/

@[expose] public section

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C} {A B : T.Algebra}

private theorem degree_eq_free_map (φ : A ⟶ B) (n : ℕ) :
    emHomDegree φ n = T.free.map ((monadPow T n).map φ.f) := by
  change ((emHom φ).left.app (Opposite.op (SimplexCategory.mk n))).app
    (Discrete.mk PUnit.unit) = _
  rw [emHom_left, twoSidedBarHom_app_app_op_mk]
  change T.free.map ((monadPow T n).map φ.f) ≫ 𝟙 _ = _
  exact Category.comp_id _

private def unmapSplitEpi (φ : A ⟶ B) (s : SplitEpi (T.map φ.f)) : SplitEpi φ.f where
  section_ := T.η.app B.A ≫ s.section_ ≫ A.a
  id := by
    change (T.η.app B.A ≫ s.section_ ≫ A.a) ≫ φ.f = 𝟙 B.A
    simp only [Category.assoc, ← φ.h, s.id_assoc, B.unit]

private def unmapSplitMono (φ : A ⟶ B) (s : SplitMono (T.map φ.f)) : SplitMono φ.f where
  retraction := T.η.app B.A ≫ s.retraction ≫ A.a
  id := by
    have hη : φ.f ≫ T.η.app B.A = T.η.app A.A ≫ T.map φ.f := T.η.naturality φ.f
    change φ.f ≫ T.η.app B.A ≫ s.retraction ≫ A.a = 𝟙 A.A
    rw [← Category.assoc φ.f, hη]
    simp only [Category.assoc, s.id_assoc, A.unit]

private def reflectDegreeSplitEpi (φ : A ⟶ B) (n : ℕ)
    (s : SplitEpi (T.free.map ((monadPow T n).map φ.f))) : SplitEpi φ.f := by
  induction n generalizing A B with
  | zero => exact unmapSplitEpi φ (s.map T.forget)
  | succ n ih => exact unmapSplitEpi φ (ih (T.free.map φ.f) s)

private def reflectDegreeSplitMono (φ : A ⟶ B) (n : ℕ)
    (s : SplitMono (T.free.map ((monadPow T n).map φ.f))) : SplitMono φ.f := by
  induction n generalizing A B with
  | zero => exact unmapSplitMono φ (s.map T.forget)
  | succ n ih => exact unmapSplitMono φ (ih (T.free.map φ.f) s)

/-- An evaluated simplicial bar component is split epic exactly when the original carrier
map has a section. The section in the bar degree is an algebra morphism. -/
theorem isSplitEpi_emHomDegree_iff (φ : A ⟶ B) (n : ℕ) :
    IsSplitEpi (emHomDegree φ n) ↔ IsSplitEpi φ.f := by
  constructor
  · rintro ⟨⟨s⟩⟩
    rw [degree_eq_free_map] at s
    exact IsSplitEpi.mk' (reflectDegreeSplitEpi φ n s)
  · rintro ⟨⟨s⟩⟩
    exact IsSplitEpi.mk' (emHomDegreeSplitEpi φ s.section_ s.id n)

/-- An evaluated simplicial bar component is split monic exactly when the original carrier
map has a retraction. The retraction in the bar degree is an algebra morphism. -/
theorem isSplitMono_emHomDegree_iff (φ : A ⟶ B) (n : ℕ) :
    IsSplitMono (emHomDegree φ n) ↔ IsSplitMono φ.f := by
  rw [degree_eq_free_map]
  constructor
  · rintro ⟨⟨s⟩⟩
    exact IsSplitMono.mk' (reflectDegreeSplitMono φ n s)
  · rintro ⟨⟨s⟩⟩
    exact IsSplitMono.mk' ((s.map (monadPow T n)).map T.free)

end CategoryTheory.Monad
