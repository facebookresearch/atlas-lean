/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyHomotopyMaps

/-!
# Actual homotopies from original degree-zero cohomology equalities

Equality of the native zero classes of two complex maps supplies an
original coboundary witness. Its degree is necessarily minus one, and
the existing native cochain/homotopy equivalence constructs the actual
homotopy. Original degree-zero precomposition and postcomposition retain
the given map components.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory
open CochainComplex.HomComplex

namespace CochainComplex.HomComplex.CohomologyClass

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L M : CochainComplex C ℤ}

/-- Original zero classes are equal exactly when the native complex maps are homotopic. -/
theorem mk_ofHom_eq_iff (f g : K ⟶ L) :
    mk (Cocycle.ofHom f) = mk (Cocycle.ofHom g) ↔ Nonempty (Homotopy f g) := by
  constructor
  · intro h
    rw [mk_eq_mk_iff] at h
    obtain ⟨m, hm, β, hβ⟩ := h
    obtain rfl : m = (-1 : ℤ) := by lia
    change δ (-1) 0 β = Cochain.ofHom f - Cochain.ofHom g at hβ
    exact ⟨(Cochain.equivHomotopy f g).symm
      ⟨β, by rw [hβ, sub_add_cancel]⟩⟩
  · rintro ⟨h⟩
    exact mk_ofHom_eq_of_homotopy h

/-- Choose an actual native homotopy from the original zero-class equality. -/
def homotopyOfMkOfHomEq (f g : K ⟶ L) (h : mk (Cocycle.ofHom f) = mk (Cocycle.ofHom g)) :
    Homotopy f g :=
  Classical.choice ((mk_ofHom_eq_iff f g).1 h)

/-- Native precomposition retains the original degree-zero composite map cocycle. -/
theorem precompMap_mk_ofHom (f : K ⟶ L) (g : L ⟶ M) :
    precompMap f (mk (Cocycle.ofHom g)) = mk (Cocycle.ofHom (f ≫ g)) := by
  rw [precompMap_mk]
  apply congrArg mk
  apply Cocycle.ext
  change (Cochain.ofHom f).comp (Cochain.ofHom g) (zero_add 0) = Cochain.ofHom (f ≫ g)
  exact (Cochain.ofHom_comp f g).symm

/-- Native postcomposition retains the original degree-zero composite map cocycle. -/
theorem postcompMap_mk_ofHom (f : K ⟶ L) (g : L ⟶ M) :
    postcompMap g (mk (Cocycle.ofHom f)) = mk (Cocycle.ofHom (f ≫ g)) := by
  rw [postcompMap_mk]
  apply congrArg mk
  apply Cocycle.ext
  change (Cochain.ofHom f).comp (Cochain.ofHom g) (add_zero 0) = Cochain.ofHom (f ≫ g)
  exact (Cochain.ofHom_comp f g).symm

end CochainComplex.HomComplex.CohomologyClass
