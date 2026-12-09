/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.CanonicalSheafCover

/-!
# Pullback stability of small effective sheaf families

On a subcanonical site `J` on `C : Type u` with `[Category.{v} C]` and
`[HasSheafify J (Type (max u v w))]`, an effective family indexed by a type small in
that value universe stays effective under any supplied family of pullback squares.
The index universe and the selected pullback objects remain independent.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.GrothendieckTopology

open Limits

universe k w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.Subcanonical] [HasSheafify J (Type (max u v w))]

/-- Let `J` be a subcanonical topology on `C : Type u` with `[Category.{v} C]` and
`[HasSheafify J (Type (max u v w))]`. For `I : Type k` with
`[Small.{max u v w} I]`, an effective family `p i : U i ⟶ X`, and `f : Y ⟶ X`,
any supplied `Q i`, `a i : Q i ⟶ U i`, `q i : Q i ⟶ Y` satisfying
`IsPullback (a i) (q i) (p i) f` form an effective family `q`.
No site pullbacks or fixed choice of the `Q i` is required. -/
theorem effectiveEpiFamily_pullback_of_isPullback
    {I : Type k} [Small.{max u v w} I]
    (U : I → Sheaf J (Type (max u v w))) (X : Sheaf J (Type (max u v w)))
    (p : ∀ i, U i ⟶ X) (h : EffectiveEpiFamily U p)
    {Y : Sheaf J (Type (max u v w))} (f : Y ⟶ X)
    (Q : I → Sheaf J (Type (max u v w))) (a : ∀ i, Q i ⟶ U i) (q : ∀ i, Q i ⟶ Y)
    (hQ : ∀ i, IsPullback (a i) (q i) (p i) f) : EffectiveEpiFamily Q q := by
  let : EffectiveEpiFamily U p := h
  have hlocal := uliftYoneda_locally_factors_of_epi_sigmaDesc J U X p
  exact effectiveEpiFamily_of_uliftYoneda_locally_factors J Q Y q
    (uliftYoneda_locally_factors_pullback J U X p hlocal f Q a q hQ)

end CategoryTheory.GrothendieckTopology
