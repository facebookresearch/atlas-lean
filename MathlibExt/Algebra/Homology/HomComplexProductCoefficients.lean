/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexClassProducts
public import MathlibExt.Algebra.Homology.HomComplexCoefficientTransport

/-!
# Actual additive coefficients of native graded products and actions

The already constructed native coefficient map retains the original cocycle
products. Consequently it preserves the descended graded class products and
the actual precomposition and postcomposition maps. These are characteristic
equations for the same actual native coefficient maps.

Only additivity of the coefficient functor is used. No assertion that it
preserves K-injectivity, arbitrary kernels or quasi-isomorphisms is introduced.
Source and target category object and morphism universes remain independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex.HomComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {K L M N : CochainComplex C ℤ}

namespace Cocycle

/-- **The actual coefficient map retains original cocycle precomposition.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds, let
`F : C ⥤ D` be additive, take an actual cochain map `f : K ⟶ L`
and a degree `n` native cocycle `z : L → M`. The coefficient image of
the actual precomposed cocycle is the actual precomposition of the coefficient
image by the original mapped cochain map.

Source: derived here. -/
theorem mapCoefficient_precomp (F : C ⥤ D) [F.Additive] (f : K ⟶ L)
    {n : ℤ} (z : Cocycle L M n) :
    mapCoefficient F (z.precomp f) =
      (mapCoefficient F z).precomp ((F.mapHomologicalComplex (.up ℤ)).map f) := by
  apply Cocycle.ext
  change ((Cochain.ofHom f).comp (z : Cochain L M n) (zero_add n)).map F =
    (Cochain.ofHom ((F.mapHomologicalComplex (.up ℤ)).map f)).comp
      ((z : Cochain L M n).map F) (zero_add n)
  rw [Cochain.map_comp, Cochain.map_ofHom]

/-- **The actual coefficient map retains original cocycle postcomposition.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds, let
`F` be additive, take an actual cochain map `g : L ⟶ M` and a degree
`n` native cocycle `z : K → L`. The coefficient image retains the original
postcomposition through the actual mapped cochain map.

Source: derived here. -/
theorem mapCoefficient_postcomp (F : C ⥤ D) [F.Additive] (g : L ⟶ M)
    {n : ℤ} (z : Cocycle K L n) :
    mapCoefficient F (z.postcomp g) =
      (mapCoefficient F z).postcomp ((F.mapHomologicalComplex (.up ℤ)).map g) := by
  apply Cocycle.ext
  change ((z : Cochain K L n).comp (Cochain.ofHom g) (add_zero n)).map F =
    ((z : Cochain K L n).map F).comp
      (Cochain.ofHom ((F.mapHomologicalComplex (.up ℤ)).map g)) (add_zero n)
  rw [Cochain.map_comp, Cochain.map_ofHom]

/-- **The actual coefficient map retains the native cocycle of an original map.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds, let
`F` be additive and take an actual cochain map `f : K ⟶ L`.
Its original degree-zero cocycle is mapped to the original native cocycle
of the actual mapped cochain map, before forming any native class.

Source: derived here. -/
theorem mapCoefficient_ofHom (F : C ⥤ D) [F.Additive] (f : K ⟶ L) :
    mapCoefficient F (ofHom f) = ofHom ((F.mapHomologicalComplex (.up ℤ)).map f) := by
  apply Cocycle.ext
  change (Cochain.ofHom f).map F = Cochain.ofHom ((F.mapHomologicalComplex (.up ℤ)).map f)
  exact Cochain.map_ofHom f F

end Cocycle

namespace CohomologyClass

/-- **The actual additive coefficient map retains the descended native graded product.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds, let
`F` be additive, take native classes `x : K → L`, `y : L → M` of
degrees `n,m`, and the original integer equation `n+m=t`. The coefficient
image of their actual descended product is the product of their actual
coefficient images, using the same native representatives and degree equation.

Source: derived here. -/
theorem mapCoefficient_gradedProduct (F : C ⥤ D) [F.Additive] {n m t : ℤ}
    (hnt : n + m = t) (x : CohomologyClass K L n) (y : CohomologyClass L M m) :
    mapCoefficient F t (gradedProduct hnt x y) =
      gradedProduct hnt (mapCoefficient F n x) (mapCoefficient F m y) := by
  refine CohomologyClass.rec ?_ x
  intro z
  refine CohomologyClass.rec ?_ y
  intro w
  simp only [gradedProduct_mk_mk, mapCoefficient_mk, Cocycle.mapCoefficient_comp]

/-- **The coefficient class map retains every actual source action.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds, let
`F` be additive, take an actual cochain map `f : K ⟶ L` and any native
degree `n` class `x : L → M`. Its actual precomposition maps to the
precomposition of its actual coefficient image by the same mapped cochain map.

Source: derived here. -/
theorem mapCoefficient_precomp (F : C ⥤ D) [F.Additive] (f : K ⟶ L)
    {n : ℤ} (x : CohomologyClass L M n) :
    mapCoefficient F n (precomp f n x) =
      precomp ((F.mapHomologicalComplex (.up ℤ)).map f) n (mapCoefficient F n x) := by
  refine CohomologyClass.rec ?_ x
  intro z
  simp only [precomp_mk, mapCoefficient_mk, Cocycle.mapCoefficient_precomp]

/-- **The coefficient class map retains every actual target action.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds, let
`F` be additive, take an actual cochain map `g : L ⟶ M` and any native
degree `n` class `x : K → L`. The coefficient class map retains the
original postcomposition through the actual mapped cochain map.

Source: derived here. -/
theorem mapCoefficient_postcomp (F : C ⥤ D) [F.Additive] (g : L ⟶ M)
    {n : ℤ} (x : CohomologyClass K L n) :
    mapCoefficient F n (postcomp g n x) =
      postcomp ((F.mapHomologicalComplex (.up ℤ)).map g) n (mapCoefficient F n x) := by
  refine CohomologyClass.rec ?_ x
  intro z
  simp only [postcomp_mk, mapCoefficient_mk, Cocycle.mapCoefficient_postcomp]

/-- **The coefficient class map retains an original degree-zero cochain-map class.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds, let
`F` be additive and take an actual cochain map `f : K ⟶ L`.
The native class of its original zero cocycle maps to the native class
of the original zero cocycle of the actual mapped cochain map.

Source: derived here. -/
theorem mapCoefficient_mk_ofHom (F : C ⥤ D) [F.Additive] (f : K ⟶ L) :
    mapCoefficient F 0 (mk (Cocycle.ofHom f)) =
      mk (Cocycle.ofHom ((F.mapHomologicalComplex (.up ℤ)).map f)) := by
  rw [mapCoefficient_mk, Cocycle.mapCoefficient_ofHom]

/-- **The coefficient class map retains the actual homotopy-invariant middle product.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds, let
`F` be additive, take actual maps `g,g' : L ⟶ M` with an actual homotopy,
classes `x : K → L`, `y : M → N` of degrees `n,m` and `n+m=t`.
The two original homotopy-related middle products have the same coefficient
image. This uses the actual native homotopy witness and the constructed product.

Source: derived here. -/
theorem mapCoefficient_middle_homotopy (F : C ⥤ D) [F.Additive]
    {g g' : L ⟶ M} (h : Homotopy g g') {n m t : ℤ} (hnt : n + m = t)
    (x : CohomologyClass K L n) (y : CohomologyClass M N m) :
    mapCoefficient F t (gradedProduct hnt (postcomp g n x) y) =
      mapCoefficient F t (gradedProduct hnt x (precomp g' m y)) := by
  exact congrArg (mapCoefficient F t) (gradedProduct_middle_homotopy h hnt x y)

end CohomologyClass

end CochainComplex.HomComplex
