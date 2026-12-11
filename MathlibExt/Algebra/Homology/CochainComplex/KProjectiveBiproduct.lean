/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Binary biproducts of K-projective complexes

Maps out of a binary biproduct split into their two actual components.
Native K-projectivity supplies a null homotopy for each component when the
target is acyclic. Pullback along the biproduct projections and addition of
homotopies give a null homotopy of the original map.

Only the binary biproducts supplied by the abelian category are used; no
countable coproduct hypothesis is needed for this finite closure statement.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual binary biproduct of two native K-projective integer cochain
complexes is K-projective. -/
theorem isKProjective_biprod (K L : CochainComplex C ℤ)
    [K.IsKProjective] [L.IsKProjective] : (K ⊞ L).IsKProjective where
  nonempty_homotopy_zero {M} f hM := by
    let hK := IsKProjective.homotopyZero ((biprod.inl : K ⟶ K ⊞ L) ≫ f) hM
    let hL := IsKProjective.homotopyZero ((biprod.inr : L ⟶ K ⊞ L) ≫ f) hM
    let h := (hK.compLeft (biprod.fst : K ⊞ L ⟶ K)).add
      (hL.compLeft (biprod.snd : K ⊞ L ⟶ L))
    refine ⟨(Homotopy.ofEq ?_).trans (h.trans (Homotopy.ofEq ?_))⟩
    · calc
        f = (𝟙 (K ⊞ L)) ≫ f := (Category.id_comp f).symm
        _ = ((biprod.fst : K ⊞ L ⟶ K) ≫ biprod.inl +
            (biprod.snd : K ⊞ L ⟶ L) ≫ biprod.inr) ≫ f := by rw [biprod.total]
        _ = _ := by rw [Preadditive.add_comp]; simp only [Category.assoc]
    · simp

end CochainComplex
