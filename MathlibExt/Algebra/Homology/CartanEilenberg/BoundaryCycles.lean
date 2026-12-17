/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Algebra.Homology.ImageToKernel
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesImage
public import Mathlib.CategoryTheory.NatIso

/-!
# Boundaries and cycles of a nonnegative chain complex

Let C be abelian and L a chain complex indexed by ℕ. Its outgoing image Bⱼ⁽out⁾=im(dFrom_L(j))
gives the two canonical short exact sequences 0 → Bⱼ₊₁⁽out⁾ → Zⱼ(L) → Hⱼ(L) → 0 and 0 → Zⱼ(L) →
Lⱼ → Bⱼ⁽out⁾ → 0. The degree-zero outgoing image is zero. Every chain map acts on these images,
cycles, terms and homology objects and gives commuting maps of both short exact sequences.

Exactness and sequence maps are transported from the arbitrary-shape CyclesImage API. The
positive-degree comparison and Abelian.imageIsoImage preserve the outgoing Limits.image model.
The outgoing objects, their factorization law, the two transported rows and their component
laws supply the boundary resolutions, bicomplex and functorial comparisons of a
Cartan–Eilenberg resolution. No separate kernel or cokernel exactness argument is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits ZeroObject

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The successor relation in the natural-number chain shape. -/
theorem chainComplexSuccRel (j : ℕ) :
    (ComplexShape.down ℕ).Rel (j + 1) j := rfl

private theorem abelianImageIso_inv_ι {X Y : C} (f : X ⟶ Y) :
    (Abelian.imageIsoImage f).inv ≫ Abelian.image.ι f = image.ι f := by
  rw [Abelian.imageIsoImage_inv]
  exact kernel.lift_ι _ _ _

private theorem factorThruImage_abelianImageIso_hom {X Y : C} (f : X ⟶ Y) :
    Abelian.factorThruImage f ≫ (Abelian.imageIsoImage f).hom = factorThruImage f := by
  apply (cancel_mono (image.ι f)).1
  rw [Category.assoc, Abelian.imageIsoImage_hom_comp_image_ι]
  exact (Abelian.image.fac f).trans (image.fac f).symm

/-- Let C be abelian and L a natural-number-indexed chain complex. Write Bⱼ⁽out⁾=im(dFrom_L(j)) for
the image of its outgoing differential, Zⱼ(L) for cycles and Hⱼ(L) for homology. For j ∈ ℕ,
boundaryFrom(L,j) is the outgoing image Bⱼ⁽out⁾. In positive degree j+1 it is the incoming
boundary of degree j; in degree zero it is zero. -/
noncomputable abbrev boundaryFrom (L : ChainComplex C ℕ) (j : ℕ) : C :=
  image (L.dFrom j)

/-- Let C be abelian and L a natural-number-indexed chain complex. Write Bⱼ⁽out⁾=im(dFrom_L(j)) for
the image of its outgoing differential, Zⱼ(L) for cycles and Hⱼ(L) for homology. For every j ∈ ℕ
there is a canonical isomorphism Bⱼ₊₁⁽out⁾ ≅ im(d_L^{j+1,j}), retaining the original
differential into degree j. -/
noncomputable def boundaryFromSuccToCanonicalImageIso
    (L : ChainComplex C ℕ) (j : ℕ) :
    L.boundaryFrom (j + 1) ≅ image (L.d (j + 1) j) :=
  image.eqToIso (L.dFrom_eq (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)) ≪≫
    (image.compIso (L.d (j + 1) j)
      (L.xNextIso (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)).inv).symm

@[reassoc (attr := simp)]
theorem boundaryFromSuccToCanonicalImageIso_hom_ι
    (L : ChainComplex C ℕ) (j : ℕ) :
    (L.boundaryFromSuccToCanonicalImageIso j).hom ≫
        image.ι (L.d (j + 1) j) =
      image.ι (L.dFrom (j + 1)) ≫
        (L.xNextIso (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)).hom := by
  change
    (image.eqToIso (L.dFrom_eq (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)) ≪≫
      (image.compIso (L.d (j + 1) j)
        (L.xNextIso (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)).inv).symm).hom ≫
        image.ι (L.d (j + 1) j) = _
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc]
  rw [image.compIso_inv_comp_image_ι]
  rw [← Category.assoc,
    ← image.eq_fac (L.dFrom_eq (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl))]
  exact congrArg (image.ι (L.dFrom (j + 1)) ≫ ·)
    (IsIso.Iso.inv_inv (L.xNextIso (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)))

/-- The outgoing successor image identifies with the canonical abelian incoming image.

The comparison retains `Limits.image(dFrom)` and uses the native image-model isomorphism
only after the positive-degree index comparison. -/
noncomputable def boundaryFromSuccToAbelianImageIso (L : ChainComplex C ℕ) (j : ℕ) :
    L.boundaryFrom (j + 1) ≅ Abelian.image (L.d (j + 1) j) :=
  L.boundaryFromSuccToCanonicalImageIso j ≪≫ (Abelian.imageIsoImage _).symm

/-- The outgoing successor boundary is the incoming differential image of the original complex. -/
noncomputable def boundaryFromSuccIso (L : ChainComplex C ℕ) (j : ℕ) :
    L.boundaryFrom (j + 1) ≅ image (L.dTo j) := by
  let eTo : image (L.dTo j) ≅ image (L.d (j + 1) j) :=
    image.eqToIso (L.dTo_eq (chainComplexSuccRel j)) ≪≫
      asIso (image.preComp (L.xPrevIso (chainComplexSuccRel j)).hom
        (L.d (j + 1) j))
  exact L.boundaryFromSuccToCanonicalImageIso j ≪≫ eTo.symm

@[reassoc (attr := simp)]
theorem boundaryFromSuccToAbelianImageIso_hom_ι (L : ChainComplex C ℕ) (j : ℕ) :
    (L.boundaryFromSuccToAbelianImageIso j).hom ≫ Abelian.image.ι (L.d (j + 1) j) =
      image.ι (L.dFrom (j + 1)) ≫
        (L.xNextIso (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)).hom := by
  simp only [boundaryFromSuccToAbelianImageIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, abelianImageIso_inv_ι]
  exact L.boundaryFromSuccToCanonicalImageIso_hom_ι j

/-- Let C be abelian and L a natural-number-indexed chain complex. Write Bⱼ⁽out⁾=im(dFrom_L(j)) for
the image of its outgoing differential, Zⱼ(L) for cycles and Hⱼ(L) for homology. The outgoing
boundary in degree zero is a zero object: B₀⁽out⁾ ≅ 0, since a nonnegative chain complex has no
differential out of degree zero. -/
noncomputable def boundaryFromZeroIso (L : ChainComplex C ℕ) :
    L.boundaryFrom 0 ≅ 0 :=
  imageZero' (L.dFrom_eq_zero (i := 0) (by simp))

/-- Let C be abelian, f : L → L′ a map of ℕ-indexed chain complexes, and j ∈ ℕ. The commuting
differential square induces a morphism Bⱼ⁽out⁾(L) → Bⱼ⁽out⁾(L′) of outgoing images. -/
noncomputable def boundaryFromMap {L L' : ChainComplex C ℕ}
    (f : L ⟶ L') (j : ℕ) :
    L.boundaryFrom j ⟶ L'.boundaryFrom j :=
  image.map (f.sqFrom j)

@[reassoc (attr := simp)]
theorem boundaryFromMap_ι {L L' : ChainComplex C ℕ}
    (f : L ⟶ L') (j : ℕ) :
    boundaryFromMap f j ≫ image.ι (L'.dFrom j) =
      image.ι (L.dFrom j) ≫ f.next j := by
  exact image.map_ι (f.sqFrom j)

@[reassoc (attr := simp)]
theorem factor_boundaryFromMap {L L' : ChainComplex C ℕ}
    (f : L ⟶ L') (j : ℕ) :
    factorThruImage (L.dFrom j) ≫ boundaryFromMap f j =
      f.f j ≫ factorThruImage (L'.dFrom j) := by
  exact image.factor_map (f.sqFrom j)

@[simp]
theorem boundaryFromMap_id (L : ChainComplex C ℕ) (j : ℕ) :
    boundaryFromMap (𝟙 L) j = 𝟙 _ := by
  change image.map (Hom.sqFrom (𝟙 L) j) = 𝟙 _
  rw [Hom.sqFrom_id, image.map_id]

@[reassoc, simp]
theorem boundaryFromMap_comp {L L' L'' : ChainComplex C ℕ}
    (f : L ⟶ L') (g : L' ⟶ L'') (j : ℕ) :
    boundaryFromMap (f ≫ g) j =
      boundaryFromMap f j ≫ boundaryFromMap g j := by
  change image.map ((f ≫ g).sqFrom j) =
    image.map (f.sqFrom j) ≫ image.map (g.sqFrom j)
  rw [Hom.sqFrom_comp, image.map_comp]

/-- The chosen outgoing-differential kernel is canonically the original cycles object. -/
noncomputable def kernelDFromIsoCycles (L : ChainComplex C ℕ) (j : ℕ) :
    kernel (L.dFrom j) ≅ L.cycles j :=
  IsLimit.conePointUniqueUpToIso (kernelIsKernel (L.dFrom j))
    (L.cyclesIsKernel j _ rfl)

/-- The kernel/cycle comparison preserves the actual cycle inclusion. -/
@[reassoc (attr := simp)]
theorem kernelDFromIsoCycles_hom_iCycles (L : ChainComplex C ℕ) (j : ℕ) :
    (L.kernelDFromIsoCycles j).hom ≫ L.iCycles j = kernel.ι (L.dFrom j) :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (kernelIsKernel (L.dFrom j)) (L.cyclesIsKernel j _ rfl)
      WalkingParallelPair.zero

/-- Let C be abelian and L a natural-number-indexed chain complex. Write Bⱼ⁽out⁾=im(dFrom_L(j)) for
the image of its outgoing differential, Zⱼ(L) for cycles and Hⱼ(L) for homology. The incoming
boundary Bⱼ₊₁⁽out⁾ maps canonically into Zⱼ(L), with composite to Lⱼ equal to its
differential-image inclusion. -/
noncomputable def boundaryToCycles (L : ChainComplex C ℕ) (j : ℕ) :
    L.boundaryFrom (j + 1) ⟶ L.cycles j :=
  (L.boundaryFromSuccToAbelianImageIso j).hom ≫ L.boundaryCyclesMap (j + 1) j

@[reassoc (attr := simp)]
theorem boundaryToCycles_i (L : ChainComplex C ℕ) (j : ℕ) :
    L.boundaryToCycles j ≫ L.iCycles j =
      image.ι (L.dFrom (j + 1)) ≫
        (L.xNextIso (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)).hom := by
  rw [boundaryToCycles, Category.assoc, boundaryCyclesMap_i]
  exact L.boundaryFromSuccToAbelianImageIso_hom_ι j

instance (L : ChainComplex C ℕ) (j : ℕ) :
    Mono (L.boundaryToCycles j) :=
  mono_of_mono_fac (L.boundaryToCycles_i j)

@[reassoc (attr := simp)]
theorem factor_boundaryToCycles (L : ChainComplex C ℕ) (j : ℕ) :
    factorThruImage (L.dFrom (j + 1)) ≫ L.boundaryToCycles j =
      L.toCycles (j + 1) j := by
  apply (cancel_mono (L.iCycles j)).1
  calc
    (factorThruImage (L.dFrom (j + 1)) ≫ L.boundaryToCycles j) ≫
        L.iCycles j =
      factorThruImage (L.dFrom (j + 1)) ≫
        image.ι (L.dFrom (j + 1)) ≫
          (L.xNextIso (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)).hom := by
            rw [Category.assoc, boundaryToCycles_i]
    _ = L.dFrom (j + 1) ≫
          (L.xNextIso (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)).hom := by
            rw [image.fac_assoc]
    _ = L.d (j + 1) j :=
      L.dFrom_comp_xNextIso (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)
    _ = L.toCycles (j + 1) j ≫ L.iCycles j := by
      rw [toCycles_i]

@[reassoc (attr := simp)]
theorem boundaryToCycles_naturality {L L' : ChainComplex C ℕ}
    (f : L ⟶ L') (j : ℕ) :
    boundaryFromMap f (j + 1) ≫ L'.boundaryToCycles j =
      L.boundaryToCycles j ≫ cyclesMap f j := by
  apply (cancel_mono (L'.iCycles j)).1
  calc
    (boundaryFromMap f (j + 1) ≫ L'.boundaryToCycles j) ≫
        L'.iCycles j =
      boundaryFromMap f (j + 1) ≫
        image.ι (L'.dFrom (j + 1)) ≫
          (L'.xNextIso (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)).hom := by
            rw [Category.assoc, L'.boundaryToCycles_i]
    _ = image.ι (L.dFrom (j + 1)) ≫ f.next (j + 1) ≫
          (L'.xNextIso (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)).hom := by
            rw [boundaryFromMap_ι_assoc]
    _ = image.ι (L.dFrom (j + 1)) ≫
          (L.xNextIso (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)).hom ≫ f.f j := by
            rw [f.next_eq (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)]
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = L.boundaryToCycles j ≫ L.iCycles j ≫ f.f j := by
      rw [L.boundaryToCycles_i_assoc]
    _ = (L.boundaryToCycles j ≫ cyclesMap f j) ≫
          L'.iCycles j := by
      rw [Category.assoc, cyclesMap_i]

/-- Let C be abelian and L a natural-number-indexed chain complex. Write Bⱼ⁽out⁾=im(dFrom_L(j)) for
the image of its outgoing differential, Zⱼ(L) for cycles and Hⱼ(L) for homology. The degree-j
short complex is Bⱼ₊₁⁽out⁾ → Zⱼ(L) → Hⱼ(L), using boundary inclusion and the canonical homology
quotient. -/
noncomputable def boundaryCyclesHomologyShortComplex
    (L : ChainComplex C ℕ) (j : ℕ) : ShortComplex C :=
  ShortComplex.mk (L.boundaryToCycles j) (L.homologyπ j) (by
    rw [boundaryToCycles, Category.assoc, boundaryCyclesMap_homologyπ, comp_zero])

/-- Let C be abelian and L a natural-number-indexed chain complex. Write Bⱼ⁽out⁾=im(dFrom_L(j)) for
the image of its outgoing differential, Zⱼ(L) for cycles and Hⱼ(L) for homology. The degree-j
short complex is Zⱼ(L) → Lⱼ → Bⱼ⁽out⁾, using the cycle inclusion and factorization of the
outgoing differential onto its image. -/
noncomputable def cyclesTermBoundaryShortComplex
    (L : ChainComplex C ℕ) (j : ℕ) : ShortComplex C :=
  ShortComplex.mk (L.iCycles j) (factorThruImage (L.dFrom j)) (by
    have h := (L.cyclesImageSequence j ((ComplexShape.down ℕ).next j)).zero
    change L.iCycles j ≫ Abelian.factorThruImage (L.dFrom j) = 0 at h
    rw [← factorThruImage_abelianImageIso_hom, ← Category.assoc, h, zero_comp])

/-- The boundary/cycle/homology data differs from the canonical sequence only in its image model. -/
noncomputable def boundaryCyclesHomologyShortComplexIso (L : ChainComplex C ℕ) (j : ℕ) :
    L.boundaryCyclesHomologyShortComplex j ≅ L.boundariesCyclesHomologySequence (j + 1) j := by
  refine ShortComplex.isoMk (L.boundaryFromSuccToAbelianImageIso j)
    (Iso.refl _) (Iso.refl _) ?_ ?_
  · change (L.boundaryFromSuccToAbelianImageIso j).hom ≫ L.boundaryCyclesMap (j + 1) j =
      L.boundaryToCycles j ≫ 𝟙 _
    rw [Category.comp_id]
    rfl
  · change (𝟙 _) ≫ L.homologyπ j = L.homologyπ j ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]

/-- The cycles/term/outgoing-image data transports the canonical sequence's image model. -/
noncomputable def cyclesTermBoundaryShortComplexIso (L : ChainComplex C ℕ) (j : ℕ) :
    L.cyclesTermBoundaryShortComplex j ≅
      L.cyclesImageSequence j ((ComplexShape.down ℕ).next j) := by
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (Abelian.imageIsoImage (L.dFrom j)).symm ?_ ?_
  · change (𝟙 _) ≫ L.iCycles j = L.iCycles j ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  · change (𝟙 _) ≫ Abelian.factorThruImage (L.dFrom j) =
      factorThruImage (L.dFrom j) ≫ (Abelian.imageIsoImage (L.dFrom j)).inv
    calc
      (𝟙 _) ≫ Abelian.factorThruImage (L.dFrom j) =
          Abelian.factorThruImage (L.dFrom j) := Category.id_comp _
      _ = factorThruImage (L.dFrom j) ≫ (Abelian.imageIsoImage (L.dFrom j)).inv := by
        apply (cancel_mono (Abelian.image.ι (L.dFrom j))).1
        calc
          Abelian.factorThruImage (L.dFrom j) ≫ Abelian.image.ι (L.dFrom j) =
              L.dFrom j := Abelian.image.fac _
          _ = factorThruImage (L.dFrom j) ≫ image.ι (L.dFrom j) := (image.fac _).symm
          _ = (factorThruImage (L.dFrom j) ≫
              (Abelian.imageIsoImage (L.dFrom j)).inv) ≫ Abelian.image.ι (L.dFrom j) := by
            rw [Category.assoc, Abelian.imageIsoImage_inv, kernel.lift_ι]

/-- Let C be abelian and L a natural-number-indexed chain complex. Write Bⱼ⁽out⁾=im(dFrom_L(j)) for
the image of its outgoing differential, Zⱼ(L) for cycles and Hⱼ(L) for homology. For every j ∈
ℕ, the canonical sequence 0 → Bⱼ₊₁⁽out⁾ → Zⱼ(L) → Hⱼ(L) → 0 is short exact. -/
theorem boundaryCyclesHomologyShortExact
    (L : ChainComplex C ℕ) (j : ℕ) :
    (L.boundaryCyclesHomologyShortComplex j).ShortExact := by
  exact ShortComplex.shortExact_of_iso (L.boundaryCyclesHomologyShortComplexIso j).symm
    (L.boundariesCyclesHomologySequence_shortExact (j + 1) j (ChainComplex.prev ℕ j))

/-- Let C be abelian and L a natural-number-indexed chain complex. Write Bⱼ⁽out⁾=im(dFrom_L(j)) for
the image of its outgoing differential, Zⱼ(L) for cycles and Hⱼ(L) for homology. For every j ∈
ℕ, the canonical sequence 0 → Zⱼ(L) → Lⱼ → Bⱼ⁽out⁾ → 0 is short exact. -/
theorem cyclesTermBoundaryShortExact
    (L : ChainComplex C ℕ) (j : ℕ) :
    (L.cyclesTermBoundaryShortComplex j).ShortExact := by
  exact ShortComplex.shortExact_of_iso (L.cyclesTermBoundaryShortComplexIso j).symm
    (L.cyclesImageSequence_shortExact j ((ComplexShape.down ℕ).next j) rfl)

/-- Native objectwise functor transport keeps the actual outgoing-image objects
while reusing the canonical incoming boundary sequence functor. -/
private noncomputable abbrev incomingSequenceFunctor (j : ℕ) :
    ChainComplex C ℕ ⥤ ShortComplex C :=
  (boundariesCyclesHomologySequenceFunctor (C := C) (c := ComplexShape.down ℕ)
    (j + 1) j).copyObj
      (fun L => L.boundaryCyclesHomologyShortComplex j)
      (fun L => (L.boundaryCyclesHomologyShortComplexIso j).symm)

/-- Native objectwise functor transport keeps the actual outgoing differential
image in the canonical cycle/term/image sequence. -/
private noncomputable abbrev outgoingSequenceFunctor (j : ℕ) :
    ChainComplex C ℕ ⥤ ShortComplex C :=
  (cyclesImageSequenceFunctor (C := C) (c := ComplexShape.down ℕ)
    j ((ComplexShape.down ℕ).next j)).copyObj
      (fun L => L.cyclesTermBoundaryShortComplex j)
      (fun L => (L.cyclesTermBoundaryShortComplexIso j).symm)

/-- For a map of nonnegative chain complexes, the induced boundary, cycle and
homology maps give the morphism of outgoing-image boundary rows. It is the
canonical incoming-sequence functor transported through the computed image isomorphisms. -/
noncomputable def boundaryCyclesHomologyMap
    {L L' : ChainComplex C ℕ} (f : L ⟶ L') (j : ℕ) :
    L.boundaryCyclesHomologyShortComplex j ⟶ L'.boundaryCyclesHomologyShortComplex j :=
  ((boundariesCyclesHomologySequenceFunctor (C := C) (c := ComplexShape.down ℕ)
    (j + 1) j).copyObj
      (fun K => K.boundaryCyclesHomologyShortComplex j)
      (fun K => (K.boundaryCyclesHomologyShortComplexIso j).symm)).map f

/-- For a map of nonnegative chain complexes, the cycle, term and outgoing-image
maps give the morphism of the actual outgoing-image rows. It reuses the canonical
cycle/image sequence functor through the computed image-model isomorphisms. -/
noncomputable def cyclesTermBoundaryMap
    {L L' : ChainComplex C ℕ} (f : L ⟶ L') (j : ℕ) :
    L.cyclesTermBoundaryShortComplex j ⟶ L'.cyclesTermBoundaryShortComplex j :=
  ((cyclesImageSequenceFunctor (C := C) (c := ComplexShape.down ℕ)
    j ((ComplexShape.down ℕ).next j)).copyObj
      (fun K => K.cyclesTermBoundaryShortComplex j)
      (fun K => (K.cyclesTermBoundaryShortComplexIso j).symm)).map f

/-- For a map `f : L → L'` of nonnegative chain complexes in an abelian category and every
`j : ℕ`, the cycle component of `boundaryCyclesHomologyMap f j` is `cyclesMap f j`. -/
@[simp]
theorem boundaryCyclesHomologyMap_τ₂ {L L' : ChainComplex C ℕ}
    (f : L ⟶ L') (j : ℕ) : (boundaryCyclesHomologyMap f j).τ₂ = cyclesMap f j := by
  change (𝟙 (L.cycles j)) ≫ (
    ((boundariesCyclesHomologySequenceFunctor (C := C) (c := ComplexShape.down ℕ)
      (j + 1) j).map f).τ₂ ≫ (𝟙 (L'.cycles j))) = cyclesMap f j
  exact (Category.id_comp _).trans
    ((Category.comp_id _).trans (boundariesCyclesHomologySequenceFunctor_map_τ₂ f (j + 1) j))

/-- For a map `f : L → L'` of nonnegative chain complexes in an abelian category and every
`j : ℕ`, the homology component of `boundaryCyclesHomologyMap f j` is `homologyMap f j`. -/
@[simp]
theorem boundaryCyclesHomologyMap_τ₃ {L L' : ChainComplex C ℕ}
    (f : L ⟶ L') (j : ℕ) : (boundaryCyclesHomologyMap f j).τ₃ = homologyMap f j := by
  change (𝟙 (L.homology j)) ≫ (
    ((boundariesCyclesHomologySequenceFunctor (C := C) (c := ComplexShape.down ℕ)
      (j + 1) j).map f).τ₃ ≫ (𝟙 (L'.homology j))) = homologyMap f j
  exact (Category.id_comp _).trans
    ((Category.comp_id _).trans (boundariesCyclesHomologySequenceFunctor_map_τ₃ f (j + 1) j))

/-- For a map `f : L → L'` of nonnegative chain complexes in an abelian category and every
`j : ℕ`, the first component of `boundaryCyclesHomologyMap f j` is the outgoing-image map
`boundaryFromMap f (j+1) : B_out(L,j+1) → B_out(L',j+1)`. -/
@[simp]
theorem boundaryCyclesHomologyMap_τ₁ {L L' : ChainComplex C ℕ}
    (f : L ⟶ L') (j : ℕ) :
    (boundaryCyclesHomologyMap f j).τ₁ = boundaryFromMap f (j + 1) := by
  apply (cancel_mono (L'.boundaryToCycles j)).1
  have h := (boundaryCyclesHomologyMap f j).comm₁₂
  change (boundaryCyclesHomologyMap f j).τ₁ ≫ L'.boundaryToCycles j =
    L.boundaryToCycles j ≫ (boundaryCyclesHomologyMap f j).τ₂ at h
  rw [boundaryCyclesHomologyMap_τ₂] at h
  exact h.trans (boundaryToCycles_naturality f j).symm

/-- For a map `f : L → L'` of nonnegative chain complexes in an abelian category and every
`j : ℕ`, the term component of `cyclesTermBoundaryMap f j` is the degree-`j` map `f.f j`. -/
@[simp]
theorem cyclesTermBoundaryMap_τ₂ {L L' : ChainComplex C ℕ}
    (f : L ⟶ L') (j : ℕ) : (cyclesTermBoundaryMap f j).τ₂ = f.f j := by
  change (𝟙 (L.X j)) ≫ (
    ((cyclesImageSequenceFunctor (C := C) (c := ComplexShape.down ℕ)
      j ((ComplexShape.down ℕ).next j)).map f).τ₂ ≫ (𝟙 (L'.X j))) = f.f j
  exact (Category.id_comp _).trans
    ((Category.comp_id _).trans
      (cyclesImageSequenceFunctor_map_τ₂ f j ((ComplexShape.down ℕ).next j)))

/-- For a map `f : L → L'` of nonnegative chain complexes in an abelian category and every
`j : ℕ`, the cycle component of `cyclesTermBoundaryMap f j` is `cyclesMap f j`. -/
@[simp]
theorem cyclesTermBoundaryMap_τ₁ {L L' : ChainComplex C ℕ}
    (f : L ⟶ L') (j : ℕ) : (cyclesTermBoundaryMap f j).τ₁ = cyclesMap f j := by
  apply (cancel_mono (L'.iCycles j)).1
  have h := (cyclesTermBoundaryMap f j).comm₁₂
  change (cyclesTermBoundaryMap f j).τ₁ ≫ L'.iCycles j =
    L.iCycles j ≫ (cyclesTermBoundaryMap f j).τ₂ at h
  rw [cyclesTermBoundaryMap_τ₂] at h
  exact h.trans (cyclesMap_i f j).symm

/-- For a map `f : L → L'` of nonnegative chain complexes in an abelian category and every
`j : ℕ`, the outgoing-image component of `cyclesTermBoundaryMap f j` is
`boundaryFromMap f j : B_out(L,j) → B_out(L',j)`. -/
@[simp]
theorem cyclesTermBoundaryMap_τ₃ {L L' : ChainComplex C ℕ}
    (f : L ⟶ L') (j : ℕ) : (cyclesTermBoundaryMap f j).τ₃ = boundaryFromMap f j := by
  apply (cancel_epi (factorThruImage (L.dFrom j))).1
  have h := (cyclesTermBoundaryMap f j).comm₂₃
  change (cyclesTermBoundaryMap f j).τ₂ ≫ factorThruImage (L'.dFrom j) =
    factorThruImage (L.dFrom j) ≫ (cyclesTermBoundaryMap f j).τ₃ at h
  rw [cyclesTermBoundaryMap_τ₂] at h
  exact h.symm.trans (factor_boundaryFromMap f j).symm

@[simp]
theorem boundaryCyclesHomologyMap_id
    (L : ChainComplex C ℕ) (j : ℕ) :
    boundaryCyclesHomologyMap (𝟙 L) j = 𝟙 _ :=
  (incomingSequenceFunctor (C := C) j).map_id L

@[reassoc, simp]
theorem boundaryCyclesHomologyMap_comp
    {L L' L'' : ChainComplex C ℕ}
    (f : L ⟶ L') (g : L' ⟶ L'') (j : ℕ) :
    boundaryCyclesHomologyMap (f ≫ g) j =
      boundaryCyclesHomologyMap f j ≫ boundaryCyclesHomologyMap g j :=
  (incomingSequenceFunctor (C := C) j).map_comp f g

@[simp]
theorem cyclesTermBoundaryMap_id
    (L : ChainComplex C ℕ) (j : ℕ) :
    cyclesTermBoundaryMap (𝟙 L) j = 𝟙 _ :=
  (outgoingSequenceFunctor (C := C) j).map_id L

@[reassoc, simp]
theorem cyclesTermBoundaryMap_comp
    {L L' L'' : ChainComplex C ℕ}
    (f : L ⟶ L') (g : L' ⟶ L'') (j : ℕ) :
    cyclesTermBoundaryMap (f ≫ g) j =
      cyclesTermBoundaryMap f j ≫ cyclesTermBoundaryMap g j :=
  (outgoingSequenceFunctor (C := C) j).map_comp f g

end HomologicalComplex

end
