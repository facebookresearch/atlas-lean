/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Logic.Equiv.Defs

/-! A finite pointed-function example: strict mates can induce different Hom tests. -/
set_option autoImplicit false

namespace ZeroAdjunctionFixture

universe u v w

def PMap {A : Type u} {B : Type v} (a : A) (b : B) :=
  { f : A → B // f a = b }

def compose {A : Type u} {B : Type v} {C : Type w}
    {a : A} {b : B} {c : C} (f : PMap a b) (g : PMap b c) : PMap a c :=
  ⟨g.val ∘ f.val, (congrArg g.val f.property).trans g.property⟩

def idAt {A : Type u} (a : A) : PMap a a := ⟨id, rfl⟩

def zeroMap {A : Type u} {B : Type v} {a : A} {b : B} (_ : PMap a b) : PMap () () :=
  idAt ()

def unitAt {A : Type u} (a : A) : PMap a () := ⟨fun _ => (), rfl⟩

def counitAt {B : Type v} (b : B) : PMap () b := ⟨fun _ => b, rfl⟩

def zeroHomEquiv {A : Type u} {B : Type v} (a : A) (b : B) :
    PMap () b ≃ PMap a () where
  toFun := fun _ => unitAt a
  invFun := fun _ => counitAt b
  left_inv := by
    intro f
    apply Subtype.ext
    funext z
    cases z
    exact f.property.symm
  right_inv := by
    intro f
    apply Subtype.ext
    funext x
    exact Subsingleton.elim _ _

/-- The identity at the zero-functor value, in the source position. -/
def q : PMap () () := idAt ()

/-- The identity at the two-point object, in the target position. -/
def r : PMap false false := idAt false

def leftMate : PMap () false :=
  compose (compose (zeroMap q) (counitAt false)) r

def rightMate : PMap () () := compose q (zeroMap r)

theorem literalMates : zeroHomEquiv () false leftMate = rightMate := by
  apply Subtype.ext
  funext z
  cases z
  rfl

def testId : PMap false false := idAt false

def testZero : PMap false false := ⟨fun _ => false, rfl⟩

def leftTest (f : PMap false false) : PMap () false := compose leftMate f

def rightTest (f : PMap () false) : PMap () false := compose rightMate f

theorem idWitness :
    testId.val true = true ∧ (leftTest testId).val () = false :=
  ⟨rfl, rfl⟩

theorem zeroWitness :
    testZero.val true = false ∧ (leftTest testZero).val () = false :=
  ⟨rfl, rfl⟩

theorem leftTest_not_injective : ¬ Function.Injective leftTest := by
  intro hinj
  have same : leftTest testId = leftTest testZero := by
    apply Subtype.ext
    funext z
    cases z
    exact idWitness.2.trans zeroWitness.2.symm
  have atTrue := congrArg (fun f : PMap false false => f.val true) (hinj same)
  have impossible : true = false :=
    idWitness.1.symm.trans (atTrue.trans zeroWitness.1)
  cases impossible

theorem rightTest_eq_self (f : PMap () false) : rightTest f = f := by
  apply Subtype.ext
  funext z
  rfl

theorem rightTest_bijective : Function.Bijective rightTest := by
  constructor
  · intro f g h
    exact (rightTest_eq_self f).symm.trans (h.trans (rightTest_eq_self g))
  · intro f
    exact ⟨f, rightTest_eq_self f⟩

end ZeroAdjunctionFixture
