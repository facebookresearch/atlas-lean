/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua, Avocado
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitDegreeImages

/-!
# The native boundary kernel as an additive functor

For a complex with native homology, its incoming boundaries are the kernel of
the native projection from cycles to homology. The induced map retains this
kernel object. The existing incoming-image comparison identifies it with the
image of the preceding differential, naturally in the original complex.

The boundary map construction extends the integer-indexed Cartan--Eilenberg
boundary maps of Weibel, Section 5.7, to every complex shape.
-/

@[expose] public noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}

/-- The actual kernel of the native cycles-to-homology projection. -/
abbrev boundaries (K : HomologicalComplex C c) (i : ι) : C :=
  kernel (K.homologyπ i)

/-- A complex map acts on the actual boundary kernel through its cycles map. -/
def boundariesMap {K L : HomologicalComplex C c} (f : K ⟶ L) (i : ι) :
    K.boundaries i ⟶ L.boundaries i :=
  kernel.lift (L.homologyπ i) (kernel.ι (K.homologyπ i) ≫ cyclesMap f i) (by
    rw [Category.assoc, ← homologyπ_naturality, ← Category.assoc,
      kernel.condition, zero_comp])

/-- The boundary map preserves the original inclusion into cycles. -/
@[reassoc (attr := simp)]
theorem boundariesMap_ι {K L : HomologicalComplex C c} (f : K ⟶ L) (i : ι) :
    boundariesMap f i ≫ kernel.ι (L.homologyπ i) =
      kernel.ι (K.homologyπ i) ≫ cyclesMap f i := by
  exact kernel.lift_ι _ _ _

@[simp]
theorem boundariesMap_id (K : HomologicalComplex C c) (i : ι) :
    boundariesMap (𝟙 K) i = 𝟙 (K.boundaries i) := by
  apply (cancel_mono (kernel.ι (K.homologyπ i))).1
  simp only [boundariesMap_ι, cyclesMap_id, Category.comp_id, Category.id_comp]

@[reassoc, simp]
theorem boundariesMap_comp {K L M : HomologicalComplex C c}
    (f : K ⟶ L) (g : L ⟶ M) (i : ι) :
    boundariesMap (f ≫ g) i = boundariesMap f i ≫ boundariesMap g i := by
  apply (cancel_mono (kernel.ι (M.homologyπ i))).1
  simp only [boundariesMap, Category.assoc, kernel.lift_ι]
  rw [← Category.assoc, kernel.lift_ι, cyclesMap_comp, Category.assoc]

@[simp]
theorem boundariesMap_zero (K L : HomologicalComplex C c) (i : ι) :
    boundariesMap (0 : K ⟶ L) i = 0 := by
  apply (cancel_mono (kernel.ι (L.homologyπ i))).1
  simp only [boundariesMap_ι, cyclesMap_zero, comp_zero, zero_comp]

/-- The boundary kernels of complexes, with their actual induced maps. -/
def boundariesFunctor (C : Type u) [Category.{v} C] [Abelian C]
    {ι : Type w} (c : ComplexShape ι) (i : ι) : HomologicalComplex C c ⥤ C where
  obj K := K.boundaries i
  map f := boundariesMap f i
  map_id K := boundariesMap_id K i
  map_comp f g := boundariesMap_comp f g i

instance boundariesFunctor_additive (C : Type u) [Category.{v} C] [Abelian C]
    {ι : Type w} (c : ComplexShape ι) (i : ι) :
    (boundariesFunctor C c i).Additive where
  map_add {K L} f g := by
    change boundariesMap (f + g) i = boundariesMap f i + boundariesMap g i
    apply (cancel_mono (kernel.ι (L.homologyπ i))).1
    simp only [boundariesMap_ι, Preadditive.add_comp]
    have h : cyclesMap (f + g) i = cyclesMap f i + cyclesMap g i := by
      change ShortComplex.cyclesMap
        (((shortComplexFunctor C c i).map f) + ((shortComplexFunctor C c i).map g)) = _
      exact ShortComplex.cyclesMap_add (C := C)
        (φ := (shortComplexFunctor C c i).map f)
        (φ' := (shortComplexFunctor C c i).map g)
    rw [h, Preadditive.comp_add]

/-- The existing incoming-image/kernel comparison is natural for these maps. -/
@[reassoc]
theorem incomingImageKernelIso_naturality {K L : HomologicalComplex C c}
    (f : K ⟶ L) (i : ι) :
    (Abelian.im (C := C)).map
        ((cyclesImageArrowFunctor (C := C) (c := c) (c.prev i) i).map f) ≫
        (incomingImageKernelIso L i).hom =
      (incomingImageKernelIso K i).hom ≫ boundariesMap f i := by
  apply (cancel_mono (kernel.ι (L.homologyπ i))).1
  let m := (Abelian.im (C := C)).map
    ((cyclesImageArrowFunctor (C := C) (c := c) (c.prev i) i).map f)
  have h := (congrArg (fun g => m ≫ g) (incomingImageKernelIso_hom_ι L i)).trans
    ((boundaryCyclesMap_naturality f (c.prev i) i).trans
      ((congrArg (fun g => g ≫ cyclesMap f i)
          (incomingImageKernelIso_hom_ι K i)).symm.trans
        ((Category.assoc (incomingImageKernelIso K i).hom
          (kernel.ι (K.homologyπ i)) (cyclesMap f i)).trans
            (congrArg (fun g => (incomingImageKernelIso K i).hom ≫ g)
              (boundariesMap_ι f i).symm))))
  exact (Category.assoc m (incomingImageKernelIso L i).hom
    (kernel.ι (L.homologyπ i))).trans
      (h.trans (Category.assoc (incomingImageKernelIso K i).hom (boundariesMap f i)
        (kernel.ι (L.homologyπ i))).symm)

end HomologicalComplex
