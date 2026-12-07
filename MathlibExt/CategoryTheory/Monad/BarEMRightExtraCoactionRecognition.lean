/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEMCoactionRightExtraDegeneracy
import all MathlibExt.CategoryTheory.Monad.BarEMCoactionRightExtraDegeneracy

/-! # Recognizing a coaction from the degree-zero repeat law -/

public section

open CategoryTheory Opposite SimplicialObject.Augmented

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}

local notation "G" => T.adj.toComonad

/-- For an original evaluated-bar right extra degeneracy, suppose the degree-zero insertion
is the comonad applied to the augmentation section, and the degree-one insertion agrees
with its whiskering after the first insertion. Then the terminal repeat law in degree zero
holds exactly when the augmentation section is a native comonad coaction. -/
theorem emEvaluatedRightExtra_repeat_zero_iff_coaction (A : T.Algebra)
    (ed : RightExtraDegeneracy (emEvaluatedAugmented A))
    (first : ed.s 0 = (G).map ed.s')
    (second : ed.s 0 ≫ ed.s 1 = ed.s 0 ≫ (G).map (ed.s 0)) :
    (ed.s 0 ≫ ed.s 1 = ed.s 0 ≫ (emEvaluatedAugmented A).left.σ (Fin.last 1)) ↔
      ∃ Q : (G).Coalgebra, Q.A = A ∧ HEq Q.a ed.s' := by
  let a : A ⟶ (G).obj A := ed.s'
  let s₀ : (G).obj A ⟶ (G).obj ((G).obj A) := ed.s 0
  have h₀ : s₀ = (G).map a := first
  have hc : a ≫ (G).ε.app A = 𝟙 A := by
    change ed.s' ≫ T.adj.counit.app A = 𝟙 A
    rw [← evaluated_augmentation A]
    exact ed.s'_comp_ε
  have deg : (emEvaluatedAugmented A).left.σ (Fin.last 1) = (G).map ((G).δ.app A) := by
    rw [evaluated_degeneracy, barEtaAtPos_rev]
    have hz : (Fin.last 1).rev = 0 := Fin.ext (by simp)
    rw [hz]
    change T.free.map (T.map (T.η.app A.A)) = T.free.map (((G).δ.app A).f)
    rw [adj_comult_carrier]
    rfl
  -- The domain has a split counit, so comonad whiskering detects equality out of it.
  have reflect {Y : T.Algebra} (f g : A ⟶ Y) : (G).map f = (G).map g ↔ f = g := by
    constructor
    · intro eq
      have nat (h : A ⟶ Y) : (G).map h ≫ (G).ε.app Y = (G).ε.app A ≫ h :=
        (G).ε.naturality h
      calc
        f = a ≫ (G).ε.app A ≫ f := by rw [← Category.assoc, hc, Category.id_comp]
        _ = a ≫ (G).map f ≫ (G).ε.app Y := by rw [nat f]
        _ = a ≫ (G).map g ≫ (G).ε.app Y := by rw [eq]
        _ = g := by rw [nat g, ← Category.assoc, hc, Category.id_comp]
    · rintro rfl
      rfl
  have repeat_iff :
      (ed.s 0 ≫ ed.s 1 = ed.s 0 ≫ (emEvaluatedAugmented A).left.σ (Fin.last 1)) ↔
        (G).map (a ≫ (G).map a) = (G).map (a ≫ (G).δ.app A) := by
    rw [second, deg]
    change (s₀ ≫ (G).map s₀ = s₀ ≫ (G).map ((G).δ.app A)) ↔ _
    rw [h₀, Functor.map_comp, Functor.map_comp]
  rw [repeat_iff, reflect]
  constructor
  · intro coassoc
    exact ⟨{ A := A, a := a, counit := hc, coassoc := coassoc.symm }, rfl, HEq.rfl⟩
  · rintro ⟨Q, hQ, h⟩
    subst A
    have ha : Q.a = a := eq_of_heq h
    rw [← ha]
    exact Q.coassoc.symm

end CategoryTheory.Monad
