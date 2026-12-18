/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexClassTransport

/-!
# Additive coefficient maps of actual Hom-complex classes

The native componentwise map of cochains under an additive functor preserves
the actual Hom-complex differential. It therefore maps native cocycles and
their original lower-degree coboundary witnesses, giving a map of the native
cohomology quotient without a kernel-preservation or K-injectivity premise.

These coefficient maps commute with the actual comparison-map readers.
Arbitrary coefficient transformations retain their original component squares,
including noninvertible coefficient maps. All category worlds are independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex.HomComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {K L M K' L' : CochainComplex C ℤ}

namespace Cocycle

/-- **The native additive coefficient map sends actual cocycles to actual cocycles.**

**Hypotheses.** Let `C,D` be preadditive categories with independent worlds,
let `F : C ⥤ D` be additive and let `z` be a degree `n` native cocycle
between actual integer-indexed cochain complexes `K,L`. The result has the
native componentwise mapped cochain as its representative. The cocycle
condition is proved from the native differential-map identity.

Source: derived here. -/
def mapCoefficient (F : C ⥤ D) [F.Additive] {n : ℤ} (z : Cocycle K L n) :
    Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) n :=
  Cocycle.mk ((z : Cochain K L n).map F) (n + 1) rfl (by
    rw [δ_map, Cocycle.δ_eq_zero, Cochain.map_zero])

/-- **The actual coefficient cocycle retains the mapped original representative.**

**Hypotheses.** Use independent-world preadditive categories and an additive
coefficient functor `F`. For any native degree `n` cocycle `z`, the underlying
cochain of its coefficient image is the native map of the original cochain.

Source: derived here. -/
@[simp]
theorem coe_mapCoefficient (F : C ⥤ D) [F.Additive] {n : ℤ} (z : Cocycle K L n) :
    (mapCoefficient F z : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) n) = (z : Cochain K L n).map F := rfl

/-- **The additive coefficient cocycle map preserves the original zero.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds, let
`F : C ⥤ D` be additive and let `n` be any integer degree.
The actual zero cocycle is sent to the actual zero cocycle of the mapped complexes.

Source: derived here. -/
@[simp]
theorem mapCoefficient_zero (F : C ⥤ D) [F.Additive] (n : ℤ) :
    mapCoefficient F (0 : Cocycle K L n) = 0 := by
  apply Cocycle.ext
  simp only [coe_mapCoefficient, Cocycle.coe_zero, Cochain.map_zero]

/-- **The additive coefficient cocycle map preserves original sums.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds, let
`F : C ⥤ D` be additive and let `z,w` be degree `n` native cocycles.
The image of their sum is the sum of their actual componentwise images.

Source: derived here. -/
@[simp]
theorem mapCoefficient_add (F : C ⥤ D) [F.Additive] {n : ℤ} (z w : Cocycle K L n) :
    mapCoefficient F (z + w) = mapCoefficient F z + mapCoefficient F w := by
  apply Cocycle.ext
  simp only [coe_mapCoefficient, Cocycle.coe_add, Cochain.map_add]

/-- **The actual coefficient cocycle map is an additive map of the native groups.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds, let
`F : C ⥤ D` be additive and let `n` be any integer. The additive map has
the already defined actual coefficient cocycle map as its unchanged function.
No preservation of kernels or K-injective objects is required.

Source: derived here. -/
def mapCoefficientAddMonoidHom (F : C ⥤ D) [F.Additive] (n : ℤ) :
    Cocycle K L n →+ Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) n where
  toFun := mapCoefficient F
  map_zero' := mapCoefficient_zero F n
  map_add' := mapCoefficient_add F

/-- **The actual coefficient map retains graded products of cocycles.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds and let
`F` be additive. Take actual composable native cocycles `z,w` of degrees
`n,m`, and the original integer equation `n+m=t`. Their native product
maps to the native product of their actual coefficient images.

Source: derived here. -/
theorem mapCoefficient_comp (F : C ⥤ D) [F.Additive] {n m t : ℤ}
    (z : Cocycle K L n) (w : Cocycle L M m) (hnm : n + m = t) :
    mapCoefficient F (z.comp w hnm) = (mapCoefficient F z).comp (mapCoefficient F w) hnm := by
  apply Cocycle.ext
  change ((z : Cochain K L n).comp (w : Cochain L M m) hnm).map F =
    ((z : Cochain K L n).map F).comp ((w : Cochain L M m).map F) hnm
  exact Cochain.map_comp (z : Cochain K L n) (w : Cochain L M m) hnm F

/-- **The coefficient map retains every actual lower-degree boundary witness.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds and let
`F` be additive. If an actual degree `n` native cocycle `z` is a coboundary,
its actual coefficient image is a coboundary. The witness is the mapped
original degree `m` cochain, with the same degree equation `m+1=n`.

Source: derived here. -/
theorem mapCoefficient_mem_coboundaries (F : C ⥤ D) [F.Additive] {n : ℤ}
    (z : Cocycle K L n) (hz : z ∈ coboundaries K L n) :
    mapCoefficient F z ∈ coboundaries ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) n := by
  obtain ⟨m, hm, w, hw⟩ := hz
  apply (mem_coboundaries_iff (mapCoefficient F z) m hm).mpr
  refine ⟨w.map F, ?_⟩
  rw [δ_map, hw]
  rfl

/-- **Additive coefficients commute with the actual comparison-map cocycle reader.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds, let
`F` be additive, take actual cochain isomorphisms `a : K ≅ K'`,
`b : L ≅ L'`, and a native degree `n` cocycle `z`. The coefficient image
of the actual reader is the actual reader through the mapped comparison
isomorphisms of the coefficient image. These are functorially constructed maps.

Source: derived here. -/
theorem mapCoefficient_transport (F : C ⥤ D) [F.Additive]
    (a : K ≅ K') (b : L ≅ L') {n : ℤ} (z : Cocycle K L n) :
    mapCoefficient F (Cocycle.transport a b z) =
      Cocycle.transport ((F.mapHomologicalComplex (.up ℤ)).mapIso a)
        ((F.mapHomologicalComplex (.up ℤ)).mapIso b) (mapCoefficient F z) := by
  apply Cocycle.ext
  simpa only [coe_mapCoefficient, Cocycle.coe_transport] using
    Cochain.transport_map F a b (z : Cochain K L n)

end Cocycle

namespace CohomologyClass

/-- **The actual coefficient cocycle map descends to the native classes.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds, let
`F : C ⥤ D` be additive and let `n` be any integer degree. The additive
map of native cohomology classes is constructed by the native quotient
descent using the proved image of every actual boundary witness.
Neither a kernel-preservation nor a K-injectivity premise is introduced.

Source: derived here. -/
def mapCoefficient (F : C ⥤ D) [F.Additive] (n : ℤ) :
    CohomologyClass K L n →+ CohomologyClass ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) n :=
  descAddMonoidHom
    ((mkAddMonoidHom (K := (F.mapHomologicalComplex (.up ℤ)).obj K)
      (L := (F.mapHomologicalComplex (.up ℤ)).obj L) (n := n)).comp
      (Cocycle.mapCoefficientAddMonoidHom F n)) (by
    intro z hz
    change mk (Cocycle.mapCoefficient F z) = 0
    exact (mk_eq_zero_iff _).mpr (Cocycle.mapCoefficient_mem_coboundaries F z hz))

/-- **The coefficient class map retains the actual mapped cocycle representative.**

**Hypotheses.** Use preadditive categories with independent worlds and an
additive coefficient functor `F`. For any native degree `n` cocycle `z`,
the coefficient image of its class is the class of its actual coefficient image.

Source: derived here. -/
@[simp]
theorem mapCoefficient_mk (F : C ⥤ D) [F.Additive] {n : ℤ} (z : Cocycle K L n) :
    mapCoefficient F n (mk z) = mk (Cocycle.mapCoefficient F z) := rfl

/-- **Actual coefficient class maps retain the comparison-map reader square.**

**Hypotheses.** Use preadditive categories with independent worlds, an
additive `F`, actual cochain isomorphisms `a : K ≅ K'`, `b : L ≅ L'`
and a degree `n` native class `x`. Coefficient mapping after the actual reader
equals the actual reader through the mapped comparisons after coefficient mapping.
The equality follows from the original representative square and quotient descent.

Source: derived here. -/
theorem mapCoefficient_transport (F : C ⥤ D) [F.Additive]
    (a : K ≅ K') (b : L ≅ L') {n : ℤ} (x : CohomologyClass K L n) :
    mapCoefficient F n (CohomologyClass.transport a b n x) =
      CohomologyClass.transport ((F.mapHomologicalComplex (.up ℤ)).mapIso a)
        ((F.mapHomologicalComplex (.up ℤ)).mapIso b) n (mapCoefficient F n x) := by
  refine CohomologyClass.rec ?_ x
  intro z
  simp only [CohomologyClass.transport_mk, mapCoefficient_mk, Cocycle.mapCoefficient_transport]

/-- **The actual coefficient class map retains graded products of representatives.**

**Hypotheses.** Use preadditive categories with independent worlds, an
additive `F`, composable native cocycles `z,w` of degrees `n,m` and `n+m=t`.
The image of the original product class is the class of the native product
of their actual mapped representatives.

Source: derived here. -/
theorem mapCoefficient_mk_comp (F : C ⥤ D) [F.Additive] {n m t : ℤ}
    (z : Cocycle K L n) (w : Cocycle L M m) (hnm : n + m = t) :
    mapCoefficient F t (mk (z.comp w hnm)) =
      mk ((Cocycle.mapCoefficient F z).comp (Cocycle.mapCoefficient F w) hnm) := by
  rw [mapCoefficient_mk, Cocycle.mapCoefficient_comp]

end CohomologyClass

/-- **Arbitrary coefficient transformations retain the original graded component square.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds, let
`F,F' : C ⥤ D` be additive and let `α : F ⟶ F'` be any actual natural
transformation. For any degree `n` native cochain `z` and `p+n=q`, the
actual mapped component commutes with `α` at the original terms `K.X p,L.X q`.
The coefficient transformation need not be invertible.

Source: derived here. -/
theorem coefficient_component_naturality (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (α : F ⟶ F') {n : ℤ} (z : Cochain K L n) (p q : ℤ) (hpq : p + n = q) :
    (z.map F).v p q hpq ≫ α.app (L.X q) =
      α.app (K.X p) ≫ (z.map F').v p q hpq := by
  exact α.naturality (z.v p q hpq)

end CochainComplex.HomComplex
