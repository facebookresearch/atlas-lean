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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering

/-!
# Reflecting pseudofunctor equivalences through a supplied quasi-inverse

A whole equivalence after postcomposition by `L` reflects to a whole equivalence
before postcomposition whenever an actual quasi-inverse of `L` is supplied.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.QuasiInverse

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wD vD uD wC vC uC wE vE uE

variable {D : Type uD} [Bicategory.{wD, vD} D]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {E : Type uE} [Bicategory.{wE, vE} E]

/-- Reflect a complete pseudofunctor equivalence through a supplied
quasi-inverse of the postcomposed pseudofunctor. -/
def reflectEquivalence (L : C ⥤ᵖ E) (Q : L.QuasiInverse)
    {K0 K1 : D ⥤ᵖ C}
    (τ : Bicategory.Equivalence (K0.comp L) (K1.comp L)) :
    Bicategory.Equivalence K0 K1 :=
  let ν0 : Bicategory.Equivalence K0 ((K0.comp L).comp Q.inverse) :=
    Bicategory.Equivalence.rebase
      (Pseudofunctor.comp_id' K0).symm
      (Pseudofunctor.comp_assoc K0 L Q.inverse)
      (Pseudofunctor.equivPfWhiskerLeft K0 Q.unitEquiv.symm)
  let ν1 : Bicategory.Equivalence K1 ((K1.comp L).comp Q.inverse) :=
    Bicategory.Equivalence.rebase
      (Pseudofunctor.comp_id' K1).symm
      (Pseudofunctor.comp_assoc K1 L Q.inverse)
      (Pseudofunctor.equivPfWhiskerLeft K1 Q.unitEquiv.symm)
  (ν0.trans (Pseudofunctor.equivPfWhiskerRight Q.inverse τ)).trans ν1.symm

/-- The reflected forward transformation is the literal three-factor paste:
the source unit restriction, the right-whiskered supplied equivalence, and the
inverse target unit restriction. -/
@[simp]
theorem reflectEquivalence_hom (L : C ⥤ᵖ E) (Q : L.QuasiInverse)
    {K0 K1 : D ⥤ᵖ C}
    (τ : Bicategory.Equivalence (K0.comp L) (K1.comp L)) :
    let ν0 : Bicategory.Equivalence K0 ((K0.comp L).comp Q.inverse) :=
      Bicategory.Equivalence.rebase
        (Pseudofunctor.comp_id' K0).symm
        (Pseudofunctor.comp_assoc K0 L Q.inverse)
        (Pseudofunctor.equivPfWhiskerLeft K0 Q.unitEquiv.symm)
    let ν1 : Bicategory.Equivalence K1 ((K1.comp L).comp Q.inverse) :=
      Bicategory.Equivalence.rebase
        (Pseudofunctor.comp_id' K1).symm
        (Pseudofunctor.comp_assoc K1 L Q.inverse)
        (Pseudofunctor.equivPfWhiskerLeft K1 Q.unitEquiv.symm)
    (reflectEquivalence L Q τ).hom =
      (ν0.hom ≫
        (Pseudofunctor.equivPfWhiskerRight Q.inverse τ).hom) ≫ ν1.inv := by
  rfl

end CategoryTheory.Pseudofunctor.QuasiInverse
