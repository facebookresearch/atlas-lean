/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Mate.Naturality

/-!
# Public clients for mate naturality

The two variance checks retain arbitrary adjunctions, noninvertible 2-cells,
and all three independent bicategory universe levels.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.MateNaturalityTests

universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {PX QX PY QY : B}
variable {lX : PX ⟶ QX} {rX : QX ⟶ PX}
variable {lY : PY ⟶ QY} {rY : QY ⟶ PY}

example (adjX : lX ⊣ rX) (adjY : lY ⊣ rY)
    {p p' : PX ⟶ PY} (q : QX ⟶ QY)
    (γ : p' ⟶ p) (α : p ≫ lY ⟶ lX ≫ q) :
    mateEquiv adjX adjY ((γ ▷ lY) ≫ α) =
      (rX ◁ γ) ≫ mateEquiv adjX adjY α :=
  mateEquiv_precomp adjX adjY q γ α

example (adjX : lX ⊣ rX) (adjY : lY ⊣ rY)
    (p : PX ⟶ PY) {q q' : QX ⟶ QY}
    (δ : q ⟶ q') (α : p ≫ lY ⟶ lX ≫ q) :
    mateEquiv adjX adjY (α ≫ lX ◁ δ) =
      mateEquiv adjX adjY α ≫ (δ ▷ rY) :=
  mateEquiv_postcomp adjX adjY p δ α

end CategoryTheory.Bicategory.MateNaturalityTests
