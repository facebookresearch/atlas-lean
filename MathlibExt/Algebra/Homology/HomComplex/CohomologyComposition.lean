/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-!
# Composition of Hom-complex cohomology classes

Native composition of integer-degree cocycles descends in both variables.
For a coboundary in the first variable, the primitive of the product has
the sign of the second degree. For a coboundary in the second variable,
the first factor is closed and no further sign is introduced.

The resulting composition is additive, scalar compatible, associative,
and compatible with precomposition and postcomposition by complex maps.
All category, morphism and scalar universes remain independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Preadditive

universe v u r

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L M N : CochainComplex C ℤ} {a b c : ℤ}

/-- A left coboundary times a closed right factor has the right-degree sign in its primitive. -/
theorem δ_comp_cocycle_primitive (x : Cochain K L (a - 1)) (y : Cocycle L M b)
    (h : a + b = c) :
    δ (c - 1) c (b.negOnePow • x.comp y.val (by omega)) =
      (δ (a - 1) a x).comp y.val h := by
  have hd := δ_comp x y.val (show a - 1 + b = c - 1 by omega)
    a (b + 1) c (by omega) rfl (by omega)
  rw [Cocycle.δ_eq_zero, Cochain.comp_zero, zero_add] at hd
  rw [δ_units_smul, hd, smul_smul, Int.units_mul_self, one_smul]

/-- A closed left factor times a right coboundary is the differential of the ordinary product. -/
theorem cocycle_comp_δ_primitive (x : Cocycle K L a) (y : Cochain L M (b - 1))
    (h : a + b = c) :
    δ (c - 1) c (x.val.comp y (by omega)) = x.val.comp (δ (b - 1) b y) h := by
  have hd := δ_comp x.val y (show a + (b - 1) = c - 1 by omega)
    (a + 1) b c rfl (by omega) (by omega)
  rw [Cocycle.δ_eq_zero, Cochain.zero_comp, smul_zero, add_zero] at hd
  exact hd

/-- In odd right degree one, the left-coboundary primitive is the negative product. -/
theorem δ_comp_degree_one_primitive (x : Cochain K L (a - 1)) (y : Cocycle L M 1) :
    δ a (a + 1) (-(x.comp y.val (by omega))) =
      (δ (a - 1) a x).comp y.val rfl := by
  simpa only [add_sub_cancel_right, Int.negOnePow_one, Units.neg_smul, one_smul] using
    δ_comp_cocycle_primitive x y (rfl : a + 1 = a + 1)

/-- Composition preserves the coboundary subgroup in its first factor. -/
theorem cocycle_comp_mem_coboundaries_left (x : Cocycle K L a) (y : Cocycle L M b)
    (h : a + b = c) (hx : x ∈ coboundaries K L a) :
    x.comp y h ∈ coboundaries K M c := by
  rw [mem_coboundaries_iff x (a - 1) (by omega)] at hx
  obtain ⟨z, hz⟩ := hx
  rw [mem_coboundaries_iff (x.comp y h) (c - 1) (by omega)]
  refine ⟨b.negOnePow • z.comp y.val (by omega), ?_⟩
  change δ (c - 1) c _ = x.val.comp y.val h
  rw [δ_comp_cocycle_primitive, hz]

/-- Composition preserves the coboundary subgroup in its second factor. -/
theorem cocycle_comp_mem_coboundaries_right (x : Cocycle K L a) (y : Cocycle L M b)
    (h : a + b = c) (hy : y ∈ coboundaries L M b) :
    x.comp y h ∈ coboundaries K M c := by
  rw [mem_coboundaries_iff y (b - 1) (by omega)] at hy
  obtain ⟨z, hz⟩ := hy
  rw [mem_coboundaries_iff (x.comp y h) (c - 1) (by omega)]
  refine ⟨x.val.comp z (by omega), ?_⟩
  change δ (c - 1) c _ = x.val.comp y.val h
  rw [cocycle_comp_δ_primitive, hz]

namespace CohomologyClass

private theorem cocycle_comp_add_right (x : Cocycle K L a) (y z : Cocycle L M b)
    (h : a + b = c) : x.comp (y + z) h = x.comp y h + x.comp z h := by
  apply Cocycle.ext
  exact Cochain.comp_add x.val y.val z.val h

private theorem cocycle_comp_add_left (x y : Cocycle K L a) (z : Cocycle L M b)
    (h : a + b = c) : (x + y).comp z h = x.comp z h + y.comp z h := by
  apply Cocycle.ext
  exact Cochain.add_comp x.val y.val z.val h

private def compCocycle (x : Cocycle K L a) (h : a + b = c) :
    CohomologyClass L M b →+ CohomologyClass K M c :=
  descAddMonoidHom
    { toFun y := mk (x.comp y h)
      map_zero' := by
        have hz : x.comp (0 : Cocycle L M b) h = 0 := by
          apply Cocycle.ext
          exact Cochain.comp_zero x.val h
        rw [hz, mk_zero]
      map_add' y z := by rw [cocycle_comp_add_right, mk_add] }
    (by
      intro y hy
      change mk (x.comp y h) = 0
      exact mk_eq_zero_iff _ |>.mpr (cocycle_comp_mem_coboundaries_right x y h hy))

private def compCocycles (h : a + b = c) :
    Cocycle K L a →+ (CohomologyClass L M b →+ CohomologyClass K M c) where
  toFun x := compCocycle x h
  map_zero' := by
    ext y
    obtain ⟨y, rfl⟩ := y.mk_surjective
    change mk ((0 : Cocycle K L a).comp y h) = 0
    have hz : (0 : Cocycle K L a).comp y h = 0 := by
      apply Cocycle.ext
      exact Cochain.zero_comp y.val h
    rw [hz, mk_zero]
  map_add' x y := by
    ext z
    obtain ⟨z, rfl⟩ := z.mk_surjective
    change mk ((x + y).comp z h) = mk (x.comp z h) + mk (y.comp z h)
    rw [cocycle_comp_add_left, mk_add]

/-- Composition on cohomology is additive separately in its two factors. -/
def compAddMonoidHom (h : a + b = c) :
    CohomologyClass K L a →+ (CohomologyClass L M b →+ CohomologyClass K M c) :=
  descAddMonoidHom (compCocycles h) (by
    intro x hx
    ext y
    obtain ⟨y, rfl⟩ := y.mk_surjective
    change mk (x.comp y h) = 0
    exact mk_eq_zero_iff _ |>.mpr (cocycle_comp_mem_coboundaries_left x y h hx))

/-- Compose actual Hom-complex cohomology classes in their integer degrees. -/
def comp (x : CohomologyClass K L a) (y : CohomologyClass L M b) (h : a + b = c) :
    CohomologyClass K M c := compAddMonoidHom h x y

/-- The descended product is the class of native cocycle composition. -/
@[simp]
theorem comp_mk_mk (x : Cocycle K L a) (y : Cocycle L M b) (h : a + b = c) :
    (mk x).comp (mk y) h = mk (x.comp y h) := rfl

@[simp]
theorem zero_comp (y : CohomologyClass L M b) (h : a + b = c) :
    (0 : CohomologyClass K L a).comp y h = 0 := by
  exact congrArg (fun f : CohomologyClass L M b →+ CohomologyClass K M c => f y)
    (map_zero (compAddMonoidHom h))

@[simp]
theorem comp_zero (x : CohomologyClass K L a) (h : a + b = c) :
    x.comp (0 : CohomologyClass L M b) h = 0 := map_zero (compAddMonoidHom h x)

theorem add_comp (x y : CohomologyClass K L a) (z : CohomologyClass L M b)
    (h : a + b = c) : (x + y).comp z h = x.comp z h + y.comp z h := by
  exact congrArg (fun f : CohomologyClass L M b →+ CohomologyClass K M c => f z)
    (map_add (compAddMonoidHom h) x y)

theorem comp_add (x : CohomologyClass K L a) (y z : CohomologyClass L M b)
    (h : a + b = c) : x.comp (y + z) h = x.comp y h + x.comp z h :=
  map_add (compAddMonoidHom h x) y z

/-- Integer-graded composition is associative with the specified degree identifications. -/
theorem comp_assoc {d ab bd s : ℤ} (x : CohomologyClass K L a)
    (y : CohomologyClass L M b) (z : CohomologyClass M N d)
    (hab : a + b = ab) (hbd : b + d = bd) (hs : a + b + d = s) :
    (x.comp y hab).comp z (by omega) = x.comp (y.comp z hbd) (by omega) := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨y, rfl⟩ := y.mk_surjective
  obtain ⟨z, rfl⟩ := z.mk_surjective
  rw [comp_mk_mk, comp_mk_mk, comp_mk_mk, comp_mk_mk]
  apply congrArg mk
  apply Cocycle.ext
  exact Cochain.comp_assoc x.val y.val z.val hab hbd hs

/-- Precompose a cohomology class by an actual complex morphism. -/
def precomp (x : CohomologyClass L M a) (f : K ⟶ L) : CohomologyClass K M a :=
  (mk (Cocycle.ofHom f)).comp x (zero_add a)

/-- Postcompose a cohomology class by an actual complex morphism. -/
def postcomp (x : CohomologyClass K L a) (f : L ⟶ M) : CohomologyClass K M a :=
  x.comp (mk (Cocycle.ofHom f)) (add_zero a)

@[simp]
theorem precomp_mk (x : Cocycle L M a) (f : K ⟶ L) :
    (mk x).precomp f = mk (x.precomp f) := rfl

@[simp]
theorem postcomp_mk (x : Cocycle K L a) (f : L ⟶ M) :
    (mk x).postcomp f = mk (x.postcomp f) := rfl

@[simp]
theorem precomp_id (x : CohomologyClass K L a) : x.precomp (𝟙 K) = x := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  rw [precomp_mk]
  apply congrArg mk
  apply Cocycle.ext
  exact Cochain.id_comp x.val

@[simp]
theorem postcomp_id (x : CohomologyClass K L a) : x.postcomp (𝟙 L) = x := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  rw [postcomp_mk]
  apply congrArg mk
  apply Cocycle.ext
  exact Cochain.comp_id x.val

/-- Precomposition can be taken before a product. -/
theorem precomp_comp (x : CohomologyClass L M a) (y : CohomologyClass M N b)
    (f : K ⟶ L) (h : a + b = c) : (x.comp y h).precomp f = (x.precomp f).comp y h := by
  exact (comp_assoc (mk (Cocycle.ofHom f)) x y (zero_add a) h (by omega)).symm

/-- Postcomposition can be taken after a product. -/
theorem comp_postcomp (x : CohomologyClass K L a) (y : CohomologyClass L M b)
    (f : M ⟶ N) (h : a + b = c) : (x.comp y h).postcomp f = x.comp (y.postcomp f) h := by
  exact comp_assoc x y (mk (Cocycle.ofHom f)) h (add_zero b) (by omega)

/-- An actual map of the middle complex may be moved across the product. -/
theorem postcomp_comp (x : CohomologyClass K L a) (y : CohomologyClass M N b)
    (f : L ⟶ M) (h : a + b = c) : (x.postcomp f).comp y h = x.comp (y.precomp f) h := by
  exact comp_assoc x (mk (Cocycle.ofHom f)) y (add_zero a) (zero_add b) (by omega)

/-- Actual degree-zero maps compose as their cohomology classes. -/
@[simp]
theorem ofHom_comp (f : K ⟶ L) (g : L ⟶ M) :
    (mk (Cocycle.ofHom f)).comp (mk (Cocycle.ofHom g)) (zero_add 0) =
      mk (Cocycle.ofHom (f ≫ g)) := by
  rw [comp_mk_mk]
  apply congrArg mk
  apply Cocycle.ext
  exact (Cochain.ofHom_comp f g).symm

/-- Successive target maps agree with their actual composite. -/
@[simp]
theorem postcomp_postcomp (x : CohomologyClass K L a) (f : L ⟶ M) (g : M ⟶ N) :
    (x.postcomp f).postcomp g = x.postcomp (f ≫ g) := by
  simp only [postcomp]
  rw [comp_assoc _ _ _ (add_zero a) (zero_add 0) (by omega), ofHom_comp]

/-- A source map commutes with a target map. -/
theorem postcomp_precomp {K' : CochainComplex C ℤ} (x : CohomologyClass K L a)
    (f : K' ⟶ K) (g : L ⟶ M) :
    (x.precomp f).postcomp g = (x.postcomp g).precomp f := by
  exact comp_assoc (mk (Cocycle.ofHom f)) x (mk (Cocycle.ofHom g))
    (zero_add a) (add_zero a) (by omega)

/-- Postcomposition on cohomology is an additive map. -/
def postcompAddMonoidHom (f : L ⟶ M) (n : ℤ) :
    CohomologyClass K L n →+ CohomologyClass K M n where
  toFun x := x.postcomp f
  map_zero' := zero_comp _ _
  map_add' x y := add_comp x y _ _

section Scalar

variable {R : Type r} [Ring R] [Linear R C]

/-- The product preserves the actual scalar action in its first factor. -/
theorem smul_comp (r : R) (x : CohomologyClass K L a) (y : CohomologyClass L M b)
    (h : a + b = c) : (r • x).comp y h = r • x.comp y h := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨y, rfl⟩ := y.mk_surjective
  rw [← mk_smul, comp_mk_mk, comp_mk_mk, ← mk_smul]
  apply congrArg mk
  apply Cocycle.ext
  exact Cochain.smul_comp r x.val y.val h

/-- The product preserves the actual scalar action in its second factor. -/
theorem comp_smul (x : CohomologyClass K L a) (r : R) (y : CohomologyClass L M b)
    (h : a + b = c) : x.comp (r • y) h = r • x.comp y h := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨y, rfl⟩ := y.mk_surjective
  rw [← mk_smul, comp_mk_mk, comp_mk_mk, ← mk_smul]
  apply congrArg mk
  apply Cocycle.ext
  exact Cochain.comp_smul x.val r y.val h

end Scalar

end CohomologyClass
end CochainComplex.HomComplex
