/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-!
# Lifting restriction homotopies to a strictly supported target

For a truncation embedding, native zero extension lifts a homotopy of the
restricted maps. The original stupid-truncation projection is invertible
at a strictly supported target. Its naturality identifies the conjugated
maps with the original maps, giving a homotopy in the full original shape.
-/

@[expose] public noncomputable section

universe u v w w'

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c') [e.IsRelIff] [e.IsTruncLE]
  {K L : HomologicalComplex C c'} [L.IsStrictlySupported e] {f g : K ⟶ L}

/-- The native restriction homotopy determines a homotopy of the original
maps whenever the target is strictly supported on the truncation embedding. -/
def ofRestriction (h : Homotopy (restrictionMap f e) (restrictionMap g e)) : Homotopy f g := by
  let E := asIso (L.πStupidTrunc e)
  let H : Homotopy (stupidTruncMap f e) (stupidTruncMap g e) := h.extend e
  let H' := (H.compLeft (K.πStupidTrunc e)).compRight E.inv
  have hf : (K.πStupidTrunc e ≫ stupidTruncMap f e) ≫ E.inv = f := by
    rw [πStupidTrunc_naturality, Category.assoc]
    change f ≫ (L.πStupidTrunc e ≫ inv (L.πStupidTrunc e)) = f
    rw [IsIso.hom_inv_id, Category.comp_id]
  have hg : (K.πStupidTrunc e ≫ stupidTruncMap g e) ≫ E.inv = g := by
    rw [πStupidTrunc_naturality, Category.assoc]
    change g ≫ (L.πStupidTrunc e ≫ inv (L.πStupidTrunc e)) = g
    rw [IsIso.hom_inv_id, Category.comp_id]
  exact (Homotopy.ofEq hf.symm).trans (H'.trans (Homotopy.ofEq hg))

end Homotopy
