/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Tricategory.Precomposition.Equivalence

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.TricategoryStruct CategoryTheory.TricategoryData
open scoped CategoryTheory.Bicategory Pseudofunctor.StrongTrans

namespace MathlibExtTest.Tricategory.Precomposition

universe x w v u

variable {T : Type u} [TricategoryData.{x, w, v, u} T]
  {a b c : T}

example (f : a ⟶ b) (g : b ⟶ c) (d : T) :
    Bicategory.Equivalence (preComp (f ≫ g) d)
      ((preComp g d).comp (preComp f d)) :=
  CategoryTheory.Tricategory.Precomposition.preCompCompEquiv (d := d) f g

example (f : a ⟶ b) (g : b ⟶ c) (d : T) :
    preComp (f ≫ g) d ⟶ (preComp g d).comp (preComp f d) :=
  (CategoryTheory.Tricategory.Precomposition.preCompCompEquiv (d := d) f g).hom

example (f : a ⟶ b) (g : b ⟶ c) (d : T) :
    (preComp g d).comp (preComp f d) ⟶ preComp (f ≫ g) d :=
  (CategoryTheory.Tricategory.Precomposition.preCompCompEquiv (d := d) f g).inv

example (e : SpecifiedBiequivalence a b) (d : T) :
    (preComp e.hom d).IsBiequivalence :=
  CategoryTheory.Tricategory.Precomposition.preComp_isBiequivalence e d

#print axioms CategoryTheory.Tricategory.Precomposition.preCompCompEquiv
#print axioms CategoryTheory.Tricategory.Precomposition.preComp_isBiequivalence

end MathlibExtTest.Tricategory.Precomposition
