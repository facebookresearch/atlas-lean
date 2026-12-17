/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyCompositionNaturality

/-!
# Native left shifts of cohomology-class composition

The existing native left shift on cocycles descends to an additive map on
the original cohomology quotient. Its boundary witness carries the shift
degree's `negOnePow`, as dictated by the native differential formula.

For a shift `s` and a second cocycle of degree `b`, shifting a composition
introduces exactly `(s*b).negOnePow`. This is the native left-shift
composition convention, with its triangular component signs retained;
it is not replaced by a degree-only sign.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {F G K : CochainComplex C ℤ} {a b c : ℤ}

namespace Cocycle

/-- The native left shift of a cocycle composition retains its actual second-degree sign. -/
theorem leftShift_comp (x : Cocycle F G a) (y : Cocycle G K b) (h : a + b = c)
    (s a' c' : ℤ) (ha : a + s = a') (hc : c + s = c') :
    (x.comp y h).leftShift s c' hc =
      (s * b).negOnePow • (x.leftShift s a' ha).comp y (by lia) := by
  ext : 1
  exact Cochain.leftShift_comp x.1 s a' ha y.1 h hc

end Cocycle

namespace CohomologyClass

/-- The actual native cocycle left shift descends through the original coboundaries. -/
def leftShiftMap (s a' : ℤ) (ha : a + s = a') :
    CohomologyClass F G a →+ CohomologyClass (F⟦s⟧) G a' :=
  descAddMonoidHom
    ((mkAddMonoidHom (F⟦s⟧) G a').comp
      (Cocycle.leftShiftAddEquiv (K := F) (L := G) a s a' ha).toAddMonoidHom) (by
      rintro x ⟨r, hr, β, hβ⟩
      change mk (x.leftShift s a' ha) = 0
      rw [mk_eq_zero_iff]
      refine ⟨r + s, by lia, s.negOnePow • β.leftShift s (r + s) rfl, ?_⟩
      rw [δ_units_smul, Cochain.δ_leftShift β s (r + s) a' rfl a ha]
      simp only [hβ, smul_smul, Int.units_mul_self, one_smul,
        Cocycle.leftShift, Cocycle.mk])

/-- The native shifted cocycle is the actual representative of the shifted quotient class. -/
@[simp]
theorem leftShiftMap_mk (x : Cocycle F G a) (s a' : ℤ) (ha : a + s = a') :
    leftShiftMap s a' ha (mk x) = mk (x.leftShift s a' ha) := rfl

/-- The descended left shift has exactly the native cochain-composition sign. -/
theorem leftShiftMap_comp (x : CohomologyClass F G a) (y : CohomologyClass G K b)
    (h : a + b = c) (s a' c' : ℤ) (ha : a + s = a') (hc : c + s = c') :
    leftShiftMap s c' hc (comp x y h) =
      (s * b).negOnePow • comp (leftShiftMap s a' ha x) y (by lia) := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨y, rfl⟩ := y.mk_surjective
  simp only [comp_mk, leftShiftMap_mk]
  rw [Cocycle.leftShift_comp x y h s a' c' ha hc]
  simpa only [mkAddMonoidHom_apply, Units.smul_def, int_smul_eq_zsmul] using
    map_zsmul (mkAddMonoidHom (F⟦s⟧) K c') (↑((s * b).negOnePow) : ℤ)
      ((x.leftShift s a' ha).comp y (by lia))

/-- A degree-zero coefficient arrow contributes no additional left-shift composition sign. -/
theorem leftShiftMap_comp_ofHom (x : CohomologyClass F G a) (g : G ⟶ K)
    (s a' : ℤ) (ha : a + s = a') :
    leftShiftMap s a' ha (comp x (mk (Cocycle.ofHom g)) (add_zero a)) =
      comp (leftShiftMap s a' ha x) (mk (Cocycle.ofHom g)) (add_zero a') := by
  simpa only [mul_zero, Int.negOnePow_zero, one_smul] using
    leftShiftMap_comp x (mk (Cocycle.ofHom g)) (add_zero a) s a' a' ha ha

end CohomologyClass

end CochainComplex.HomComplex
