/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.CellularSource

/-! # Readback of the original data in a cellular source -/

open CategoryTheory Limits MorphismProperty
open HomotopicalAlgebra

universe w v u

noncomputable section

variable {C : Type u} [Category.{v} C]

section RelativeCells

variable {P : MorphismProperty C} {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O]
  [WellFoundedLT O] {X Y A : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => P.homFamily) f)

example (t : CellularSubcomplex c) : t.hom ≫ t.inclusion = f := t.fac

example (t : CellularSubcomplex c) (a : t.complex.Cells) :
    a.ι ≫ t.inclusion =
      eqToHom (congrArg (fun p : P.toSet => p.1.right) (t.originalCell_label a)) ≫
        (t.originalCell a).ι := t.originalCell_inclusion a

example {γ : Cardinal.{w}} (h : IsCellularCompactAt P A γ) (g : A ⟶ Y) :
    ∃ t : CellularSubcomplex c,
      Cardinal.mk t.complex.Cells ≤ γ ∧ ∃ k : A ⟶ t.endpoint, k ≫ t.inclusion = g :=
  h O X Y f c g

end RelativeCells

variable [ModelCategory C] {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (cellular : CellularSource d)

example (i : d.I.toSet) : IsCellularCompact.{w} d.I i.1.left :=
  cellular.I_domains_compact i

example (j : d.J.toSet) : IsUniformlySmallRelativeTo.{w} d.I j.1.left :=
  cellular.J_domains_small j

example {A B : C} (f : A ⟶ B) (hf : cofibrations C f) : Mono f :=
  cellular.mono_of_cofibration f hf

example {A B : C} (f : A ⟶ B) (hf : cofibrations C f) :
    IsLimit (Fork.ofι f (pushout.condition (f := f) (g := f))) :=
  cellular.originalPushoutEqualizer f hf

end
