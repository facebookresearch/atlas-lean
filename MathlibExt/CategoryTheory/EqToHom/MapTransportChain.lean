/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

public import Mathlib.CategoryTheory.EqToHom

/-!
# Whole mapped arrows through chained equality transports

The same supplied chart equations compose through their actual source and
target equality dictionaries, retaining the original mapped arrow.
-/

@[expose] public section
namespace CategoryTheory
namespace Functor

section MapTransportChain
universe u a w b

/-- Whole supplied chart equations return through their exact source and target dictionaries. -/
theorem map_transport_chain {C : Type u} [Category.{a} C] {D : Type w} [Category.{b} D]
    (R : C ⥤ D) {P Q : C} {A H K : D} (c : A ⟶ R.obj P)
    (x y : P ⟶ Q) (r : A ⟶ K) (z : A ⟶ K) (p : R.obj Q = H) (q : H = K) (t : R.obj Q = K)
    (hr : r = c ≫ R.map x ≫ eqToHom p ≫ eqToHom q)
    (hxy : x = y) (hpq : eqToHom p ≫ eqToHom q = eqToHom t)
    (hz : (c ≫ R.map y) ≫ eqToHom t = z) : r = z := by
  have hcast := congrArg (fun k => (c ≫ R.map x) ≫ k) hpq
  have hmap := congrArg (fun k => (c ≫ R.map k) ≫ eqToHom t) hxy
  have hassoc : c ≫ R.map x ≫ eqToHom p ≫ eqToHom q =
      (c ≫ R.map x) ≫ (eqToHom p ≫ eqToHom q) := by
    simp only [Category.assoc]
  exact hr.trans (hassoc.trans (hcast.trans (hmap.trans hz)))

end MapTransportChain

end Functor
end CategoryTheory
