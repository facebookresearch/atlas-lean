/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyCompositionShift

/-!
# Ground-scalar linearity of the actual cohomology composition

In a linear preadditive category, native cocycle composition and its actual
two-variable quotient are linear over the original commutative ground ring.
The scalar actions are the existing native cohomology module actions.
The same linearity applies to original degree-zero coefficient maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex.CohomologyClass

universe r u v

variable (R : Type r) [CommRing R] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear R C] {F G K : CochainComplex C ℤ} {a b c : ℤ}

/-- The actual quotient composition is linear in the original first variable. -/
theorem smul_comp (r : R) (x : CohomologyClass F G a) (y : CohomologyClass G K b)
    (h : a + b = c) : comp (r • x) y h = r • comp x y h := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨y, rfl⟩ := y.mk_surjective
  have hc : (r • x).comp y h = r • x.comp y h := by
    ext : 1
    exact Cochain.smul_comp r x.1 y.1 h
  simpa only [← mk_smul, comp_mk] using congrArg mk hc

/-- The actual quotient composition is linear in the original second variable. -/
theorem comp_smul (r : R) (x : CohomologyClass F G a) (y : CohomologyClass G K b)
    (h : a + b = c) : comp x (r • y) h = r • comp x y h := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨y, rfl⟩ := y.mk_surjective
  have hc : x.comp (r • y) h = r • x.comp y h := by
    ext : 1
    exact Cochain.comp_smul x.1 r y.1 h
  simpa only [← mk_smul, comp_mk] using congrArg mk hc

/-- Original coefficient postcomposition retains the existing native ground-scalar action. -/
theorem postcompMap_smul (g : G ⟶ K) (r : R) (x : CohomologyClass F G a) :
    postcompMap g (r • x) = r • postcompMap g x := by
  simp only [← comp_ofHom_right]
  exact smul_comp R r x (mk (Cocycle.ofHom g)) (add_zero a)

end CochainComplex.HomComplex.CohomologyClass
