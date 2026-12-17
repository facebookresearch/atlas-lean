/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyClassMaps
public import Mathlib.Algebra.Homology.DerivedCategory.SmallShiftedHom

/-!
# Composition of native Hom-complex cohomology classes

Native cocycle composition descends through the original coboundary quotient
in both variables. The native Leibniz formula gives a sign in the first
boundary witness, namely the second cocycle degree's `negOnePow`. The second
boundary witness needs no sign. Composition itself is native cocycle
composition, with its original integer degree and order.

The resulting additive composition is associative, retains degree-zero
precomposition and postcomposition, and its native derived-category reader
is the actual shifted composition. No cohomology or derived-category
equivalence is reconstructed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe u v t

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {F G K L : CochainComplex C ℤ} {a b c : ℤ}

namespace Cocycle

/-- Native cocycle composition is additive in the first variable. -/
def compRightAddHom (y : Cocycle G K b) (h : a + b = c) :
    Cocycle F G a →+ Cocycle F K c where
  toFun x := x.comp y h
  map_zero' := by
    ext : 1
    exact Cochain.zero_comp y.1 h
  map_add' x x' := by
    ext : 1
    exact Cochain.add_comp x.1 x'.1 y.1 h

/-- Native cocycle composition is additive in the second variable. -/
def compLeftAddHom (x : Cocycle F G a) (h : a + b = c) :
    Cocycle G K b →+ Cocycle F K c where
  toFun y := x.comp y h
  map_zero' := by
    ext : 1
    exact Cochain.comp_zero x.1 h
  map_add' y y' := by
    ext : 1
    exact Cochain.comp_add x.1 y.1 y'.1 h

@[simp]
theorem add_comp (x x' : Cocycle F G a) (y : Cocycle G K b) (h : a + b = c) :
    (x + x').comp y h = x.comp y h + x'.comp y h :=
  (compRightAddHom y h).map_add x x'

@[simp]
theorem comp_add (x : Cocycle F G a) (y y' : Cocycle G K b) (h : a + b = c) :
    x.comp (y + y') h = x.comp y h + x.comp y' h :=
  (compLeftAddHom x h).map_add y y'

@[simp]
theorem zero_comp (y : Cocycle G K b) (h : a + b = c) :
    (0 : Cocycle F G a).comp y h = 0 := (compRightAddHom y h).map_zero

@[simp]
theorem comp_zero (x : Cocycle F G a) (h : a + b = c) :
    x.comp (0 : Cocycle G K b) h = 0 := (compLeftAddHom x h).map_zero

/-- Actual cocycle composition has the same associativity as the native cochain operation. -/
theorem comp_assoc (x : Cocycle F G a) (y : Cocycle G K b) (z : Cocycle K L c) :
    (x.comp y rfl).comp z rfl = x.comp (y.comp z rfl) (by lia) := by
  ext : 1
  exact Cochain.comp_assoc x.1 y.1 z.1 rfl rfl rfl

end Cocycle

namespace CohomologyClass

/-- The first-factor coboundary has an explicit witness with the native second-degree sign. -/
theorem comp_coboundary_left_witness (x : Cocycle F G a) (y : Cocycle G K b)
    (h : a + b = c) (r : ℤ) (hr : r + 1 = a) (β : Cochain F G r)
    (hβ : δ r a β = x.1) :
    δ (r + b) c (b.negOnePow • β.comp y.1 rfl) = (x.comp y h).1 := by
  rw [δ_units_smul, δ_comp β y.1 rfl a (b + 1) c (by lia) hr rfl]
  simp only [Cocycle.δ_eq_zero, Cochain.comp_zero, zero_add, hβ,
    smul_smul, Int.units_mul_self, one_smul]
  rfl

/-- The second-factor coboundary has the original unsigned cochain-composition witness. -/
theorem comp_coboundary_right_witness (x : Cocycle F G a) (y : Cocycle G K b)
    (h : a + b = c) (r : ℤ) (hr : r + 1 = b) (β : Cochain G K r)
    (hβ : δ r b β = y.1) :
    δ (a + r) c (x.1.comp β rfl) = (x.comp y h).1 := by
  rw [δ_comp x.1 β rfl (a + 1) b c (by lia) rfl hr]
  simp only [Cocycle.δ_eq_zero, Cochain.zero_comp, smul_zero, add_zero, hβ]
  rfl

/-- An actual first-factor boundary remains a boundary under cocycle composition. -/
theorem comp_mem_coboundaries_left (x : Cocycle F G a) (hx : x ∈ coboundaries F G a)
    (y : Cocycle G K b) (h : a + b = c) : x.comp y h ∈ coboundaries F K c := by
  obtain ⟨r, hr, β, hβ⟩ := hx
  exact ⟨r + b, by lia, b.negOnePow • β.comp y.1 rfl,
    comp_coboundary_left_witness x y h r hr β hβ⟩

/-- An actual second-factor boundary remains a boundary under cocycle composition. -/
theorem comp_mem_coboundaries_right (x : Cocycle F G a) (y : Cocycle G K b)
    (hy : y ∈ coboundaries G K b) (h : a + b = c) : x.comp y h ∈ coboundaries F K c := by
  obtain ⟨r, hr, β, hβ⟩ := hy
  exact ⟨a + r, by lia, x.1.comp β rfl,
    comp_coboundary_right_witness x y h r hr β hβ⟩

/-- Composition with a fixed native cocycle descends in the first quotient variable. -/
def compRightCocycle (y : Cocycle G K b) (h : a + b = c) :
    CohomologyClass F G a →+ CohomologyClass F K c :=
  descAddMonoidHom ((mkAddMonoidHom F K c).comp (Cocycle.compRightAddHom y h)) (by
    intro x hx
    change mk (x.comp y h) = 0
    rw [mk_eq_zero_iff]
    exact comp_mem_coboundaries_left x hx y h)

@[simp]
theorem compRightCocycle_mk (x : Cocycle F G a) (y : Cocycle G K b) (h : a + b = c) :
    compRightCocycle y h (mk x) = mk (x.comp y h) := rfl

/-- The remaining cocycle variable acts additively on the already descended first quotient. -/
def compLeftClass (x : CohomologyClass F G a) (h : a + b = c) :
    Cocycle G K b →+ CohomologyClass F K c where
  toFun y := compRightCocycle y h x
  map_zero' := by
    obtain ⟨x, rfl⟩ := x.mk_surjective
    simp only [compRightCocycle_mk, Cocycle.comp_zero, mk_zero]
  map_add' y y' := by
    obtain ⟨x, rfl⟩ := x.mk_surjective
    simp only [compRightCocycle_mk, Cocycle.comp_add, mk_add]

/-- Actual cocycle composition descends additively through both native coboundary quotients. -/
def compHom (x : CohomologyClass F G a) (h : a + b = c) :
    CohomologyClass G K b →+ CohomologyClass F K c :=
  descAddMonoidHom (compLeftClass x h) (by
    intro y hy
    obtain ⟨x, rfl⟩ := x.mk_surjective
    change mk (x.comp y h) = 0
    rw [mk_eq_zero_iff]
    exact comp_mem_coboundaries_right x y hy h)

/-- Composition of native Hom-complex cohomology classes with their original integer degree. -/
def comp (x : CohomologyClass F G a) (y : CohomologyClass G K b) (h : a + b = c) :
    CohomologyClass F K c := compHom x h y

@[simp]
theorem comp_mk (x : Cocycle F G a) (y : Cocycle G K b) (h : a + b = c) :
    comp (mk x) (mk y) h = mk (x.comp y h) := rfl

@[simp]
theorem comp_add (x : CohomologyClass F G a) (y y' : CohomologyClass G K b) (h : a + b = c) :
    comp x (y + y') h = comp x y h + comp x y' h := (compHom x h).map_add y y'

@[simp]
theorem comp_zero (x : CohomologyClass F G a) (h : a + b = c) :
    comp x (0 : CohomologyClass G K b) h = 0 := (compHom x h).map_zero

@[simp]
theorem add_comp (x x' : CohomologyClass F G a) (y : CohomologyClass G K b) (h : a + b = c) :
    comp (x + x') y h = comp x y h + comp x' y h := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨x', rfl⟩ := x'.mk_surjective
  obtain ⟨y, rfl⟩ := y.mk_surjective
  rw [← mk_add, comp_mk, Cocycle.add_comp, mk_add]
  simp only [comp_mk]

@[simp]
theorem zero_comp (y : CohomologyClass G K b) (h : a + b = c) :
    comp (0 : CohomologyClass F G a) y h = 0 := by
  obtain ⟨y, rfl⟩ := y.mk_surjective
  change comp (mk (0 : Cocycle F G a)) (mk y) h = 0
  rw [comp_mk, Cocycle.zero_comp, mk_zero]

/-- The two-variable descended composition is the original associative cocycle operation. -/
theorem comp_assoc (x : CohomologyClass F G a) (y : CohomologyClass G K b)
    (z : CohomologyClass K L c) :
    comp (comp x y rfl) z rfl = comp x (comp y z rfl) (by lia) := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨y, rfl⟩ := y.mk_surjective
  obtain ⟨z, rfl⟩ := z.mk_surjective
  simpa only [comp_mk] using congrArg mk (Cocycle.comp_assoc x y z)

/-- Degree-zero composition in the first variable is the existing native precomposition reader. -/
theorem comp_ofHom_left (f : F ⟶ G) (y : CohomologyClass G K b) :
    comp (mk (Cocycle.ofHom f)) y (zero_add b) = precompMap f y := by
  obtain ⟨y, rfl⟩ := y.mk_surjective
  rfl

/-- Degree-zero composition in the second variable is the existing native coefficient reader. -/
theorem comp_ofHom_right (x : CohomologyClass F G a) (g : G ⟶ K) :
    comp x (mk (Cocycle.ofHom g)) (add_zero a) = postcompMap g x := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  rfl

end CohomologyClass
end Preadditive

namespace CohomologyClass

section Derived

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {F G K : CochainComplex C ℤ} {a b c : ℤ}

/-- The native derived-category reader carries quotient composition to shifted composition. -/
theorem toShiftedHom_comp (x : CohomologyClass F G a) (y : CohomologyClass G K b)
    (h : a + b = c) :
    toShiftedHom (C := C) (K := F) (L := K) (n := c) (comp x y h) =
      ShiftedHom.comp (C := DerivedCategory C)
        (X := DerivedCategory.Q.obj F) (Y := DerivedCategory.Q.obj G)
        (Z := DerivedCategory.Q.obj K) (a := a) (b := b) (c := c)
        (toShiftedHom (C := C) (K := F) (L := G) (n := a) x)
        (toShiftedHom (C := C) (K := G) (L := K) (n := b) y)
        (show b + a = c from (add_comm b a).trans h) := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨y, rfl⟩ := y.mk_surjective
  simp only [comp_mk, toShiftedHom_mk]
  rw [← ShiftedHom.map_comp,
    Cocycle.shiftedHomComp_equivHomShift_symm y (Cocycle.equivHomShift.symm x) (by lia)]
  simp only [AddEquiv.apply_symm_apply]

end Derived
end CohomologyClass

end CochainComplex.HomComplex
