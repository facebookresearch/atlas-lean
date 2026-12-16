/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntegerHorseshoeRows

/-!
# Actual integer CE cycle, boundary and homology augmentations

The native cycle and homology charts commute with the original horseshoe
augmentation. The kernel of their actual projection recovers the stored
boundary resolution, rather than a supplied boundary-model isomorphism.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
universe u v

namespace HomologicalComplex.IntegerCartanEilenberg.Data

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A : ChainComplex C ℤ} (P : Data A)

@[reassoc]
theorem rowCyclesIso_hom_i (r : ℕ) (q : ℤ) :
    (P.rowCyclesIso r q).hom ≫ (P.termHorseshoe (q + 1)).i.f r =
      (P.bicomplex.X r).iCycles (q + 1) := by
  dsimp only [rowCyclesIso, Iso.trans_hom]
  rw [Category.assoc, ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
    HomologicalComplex.cyclesIsoSc'_hom_iCycles]

@[reassoc]
theorem rowHomologyIso_homologyπ (r : ℕ) (q : ℤ) :
    (P.bicomplex.X r).homologyπ (q + 1) ≫ (P.rowHomologyIso r q).hom =
      (P.rowCyclesIso r q).hom ≫ (P.cycleHorseshoe (q + 1)).p.f r := by
  dsimp only [rowHomologyIso, rowCyclesIso, Iso.trans_hom]
  simp only [Category.assoc]
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
  rfl

theorem rowCyclesIso_naturality (r : ℕ) (q : ℤ) :
    cyclesMap (P.bicomplex.d (r + 1) r) (q + 1) ≫ (P.rowCyclesIso r q).hom =
      (P.rowCyclesIso (r + 1) q).hom ≫ (P.cycleResolution (q + 1)).complex.d (r + 1) r := by
  letI : Mono ((P.termHorseshoe (q + 1)).i.f r) :=
    (P.termComponentShortExact r (q + 1)).mono_f
  apply (cancel_mono ((P.termHorseshoe (q + 1)).i.f r)).1
  calc
    (cyclesMap (P.bicomplex.d (r + 1) r) (q + 1) ≫ (P.rowCyclesIso r q).hom) ≫ _ =
        cyclesMap (P.bicomplex.d (r + 1) r) (q + 1) ≫
          (P.bicomplex.X r).iCycles (q + 1) := by rw [Category.assoc, P.rowCyclesIso_hom_i]
    _ = (P.bicomplex.X (r + 1)).iCycles (q + 1) ≫
        (P.termResolution (q + 1)).complex.d (r + 1) r := by
      rw [cyclesMap_i, P.bicomplex_d₁]
    _ = (P.rowCyclesIso (r + 1) q).hom ≫ (P.termHorseshoe (q + 1)).i.f (r + 1) ≫
        (P.termResolution (q + 1)).complex.d (r + 1) r := by rw [P.rowCyclesIso_hom_i_assoc]
    _ = ((P.rowCyclesIso (r + 1) q).hom ≫
        (P.cycleResolution (q + 1)).complex.d (r + 1) r) ≫ _ := by
      rw [Category.assoc, (P.termHorseshoe (q + 1)).i.comm, ← Category.assoc]

/-- **Row Cycles.** Let $\mathcal C$ be abelian and $A$ an integer-indexed chain complex. Choose
projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$; the two horseshoes
give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. Applying the integer-degree
cycles functor $Z_p$ to the nonnegative resolution rows gives their cycles complex.

Source: derived here. -/
def rowCycles (p : ℤ) : ChainComplex C ℕ :=
  ((cyclesFunctor C (.down ℤ) p).mapHomologicalComplex (.down ℕ)).obj P.bicomplex

/-- **Row Cycles Complex Iso.** Let $\mathcal C$ be abelian and $A$ an integer-indexed chain
complex. Choose projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$; the
two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. The cycles
complex is isomorphic, with its resolution differential, to $S_p$.

Source: derived here. -/
def rowCyclesComplexIso (p : ℤ) : P.rowCycles p ≅ (P.cycleResolution p).complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r => by simpa only [Int.sub_add_cancel] using P.rowCyclesIso r (p - 1))
    (fun r s hrs => by
      obtain rfl : s + 1 = r := hrs
      simpa only [Int.sub_add_cancel] using (P.rowCyclesIso_naturality s (p - 1)).symm)

/-- **Row Cycle Homology Projection.** Let $\mathcal C$ be abelian and $A$ an integer-indexed
chain complex. Choose projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$;
the two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. The maps
from cycles to homology assemble into a chain map $Z_p(R)\to H_p(R)$ in resolution degree.

Source: derived here. -/
def rowCycleHomologyProjection (p : ℤ) : P.rowCycles p ⟶ P.rowHomology p where
  f r := (P.bicomplex.X r).homologyπ p
  comm' r s _ := homologyπ_naturality (P.bicomplex.d r s) p

theorem rowCycleHomologyProjection_comm (p : ℤ) :
    P.rowCycleHomologyProjection p ≫ (P.rowHomologyComplexIso p).hom =
      (P.rowCyclesComplexIso p).hom ≫ (P.cycleHorseshoe p).p := by
  ext r
  simpa only [HomologicalComplex.comp_f, Int.sub_add_cancel] using
    (P.rowHomologyIso_homologyπ r (p - 1))

/-- **Row Boundaries.** Let $\mathcal C$ be abelian and $A$ an integer-indexed chain complex.
Choose projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$; the two
horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. The boundary
resolution complex is $\ker(Z_p(R)\to H_p(R))$.

Source: derived here. -/
def rowBoundaries (p : ℤ) : ChainComplex C ℕ :=
  kernel (P.rowCycleHomologyProjection p)

/-- **Row Boundaries Complex Iso.** Let $\mathcal C$ be abelian and $A$ an integer-indexed chain
complex. Choose projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$; the
two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. The boundary
complex is isomorphic to the chosen projective resolution of $B_p(A)$, via its kernel
coordinates.

Source: derived here. -/
def rowBoundariesComplexIso (p : ℤ) :
    P.rowBoundaries p ≅ (P.boundaryResolution p).complex :=
  kernel.mapIso (P.rowCycleHomologyProjection p) (P.cycleHorseshoe p).p
    (P.rowCyclesComplexIso p) (P.rowHomologyComplexIso p) (P.rowCycleHomologyProjection_comm p) ≪≫
      ((P.cycleHorseshoe p).shortExact.fIsKernel.conePointUniqueUpToIso
        (kernelIsKernel (P.cycleHorseshoe p).p)).symm

/-- **Boundary resolution from row coordinates.** Let $\mathcal C$ be abelian and $A$ an
integer-indexed chain
complex. Choose projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$; the
two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. The boundary
complex with its transported augmentation is a projective resolution of $B_p(A)$.

Source: derived here. -/
def actualRowBoundaryResolution (p : ℤ) : ProjectiveResolution (boundary A p) where
  complex := P.rowBoundaries p
  projective r := Projective.of_iso
    (((HomologicalComplex.eval C (.down ℕ) r).mapIso (P.rowBoundariesComplexIso p)).symm)
    ((P.boundaryResolution p).projective r)
  π := (P.rowBoundariesComplexIso p).hom ≫ (P.boundaryResolution p).π
  quasiIso := by infer_instance

@[reassoc]
theorem rowBoundariesComplexIso_hom_i (p : ℤ) :
    (P.rowBoundariesComplexIso p).hom ≫ (P.cycleHorseshoe p).i =
      kernel.ι (P.rowCycleHomologyProjection p) ≫ (P.rowCyclesComplexIso p).hom := by
  let h := (P.cycleHorseshoe p).shortExact.fIsKernel
  let k := kernelIsKernel (P.cycleHorseshoe p).p
  let e := h.conePointUniqueUpToIso k
  have he : e.hom ≫ kernel.ι (P.cycleHorseshoe p).p = (P.cycleHorseshoe p).i :=
    IsLimit.conePointUniqueUpToIso_hom_comp h k WalkingParallelPair.zero
  have hei : e.inv ≫ (P.cycleHorseshoe p).i = kernel.ι (P.cycleHorseshoe p).p := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  change ((kernel.mapIso (P.rowCycleHomologyProjection p) (P.cycleHorseshoe p).p
      (P.rowCyclesComplexIso p) (P.rowHomologyComplexIso p)
      (P.rowCycleHomologyProjection_comm p)).hom ≫ e.inv) ≫ (P.cycleHorseshoe p).i = _
  rw [Category.assoc, hei]
  simp only [kernel.mapIso, kernel.map, kernel.lift_ι]

/-- **Cycles augmentation compatibility.** Let $\mathcal C$ be abelian and $A$ an
integer-indexed chain
complex. Choose projective resolutions of its boundaries $B_p(A)$ and homology $H_p(A)$; the
two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. The cycles
coordinates in resolution degree zero commute with the map on cycles induced by the
augmentation.

Source: derived here. -/
theorem rowCyclesIso_originalAugmentation (p : ℤ) :
    cyclesMap P.rowZeroAugmentation p =
      (P.rowCyclesComplexIso p).hom.f 0 ≫ (P.cycleResolution p).π.f 0 := by
  apply (cancel_mono (A.iCycles p)).1
  rw [cyclesMap_i, Category.assoc]
  have h := HomologicalComplex.congr_hom (P.termHorseshoe p).i_augmentation 0
  change (P.termHorseshoe p).i.f 0 ≫ (P.termResolution p).π.f 0 =
    (P.cycleResolution p).π.f 0 ≫ A.iCycles p at h
  rw [← h, ← Category.assoc]
  have hi := P.rowCyclesIso_hom_i 0 (p - 1)
  simpa only [Int.sub_add_cancel, rowZeroAugmentation] using
    (congrArg (fun f => f ≫ (P.termResolution p).π.f 0) hi).symm

/-- **Homology augmentation compatibility.** Let $\mathcal C$ be abelian and $A$ an
integer-indexed chain complex. Choose projective resolutions of its boundaries $B_p(A)$ and
homology $H_p(A)$; the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. The homology-row augmentation is the map induced by the complex augmentation on
$H_p$.

Source: derived here. -/
theorem rowHomologyComplexIso_originalAugmentation (p : ℤ) :
    (P.rowHomologyComplexIso p).hom.f 0 ≫ (P.homologyResolution p).π.f 0 =
      homologyMap P.rowZeroAugmentation p := by
  apply (cancel_epi ((P.bicomplex.X 0).homologyπ p)).1
  rw [homologyπ_naturality]
  have h := HomologicalComplex.congr_hom (P.cycleHorseshoe p).p_augmentation 0
  change (P.cycleHorseshoe p).p.f 0 ≫ (P.homologyResolution p).π.f 0 =
    (P.cycleResolution p).π.f 0 ≫ A.homologyπ p at h
  have hp := P.rowHomologyIso_homologyπ 0 (p - 1)
  have hp' : (P.bicomplex.X 0).homologyπ p ≫ (P.rowHomologyComplexIso p).hom.f 0 =
      (P.rowCyclesComplexIso p).hom.f 0 ≫ (P.cycleHorseshoe p).p.f 0 := by
    simpa only [Int.sub_add_cancel] using hp
  rw [← Category.assoc, hp', Category.assoc, h]
  rw [← Category.assoc, ← P.rowCyclesIso_originalAugmentation]

/-- **Boundary augmentation compatibility.** Let $\mathcal C$ be abelian and $A$ an
integer-indexed chain complex. Choose projective resolutions of its boundaries $B_p(A)$ and
homology $H_p(A)$; the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. The boundary-row augmentation is the map induced by the complex augmentation on
$B_p$.

Source: derived here. -/
theorem rowBoundariesComplexIso_originalAugmentation (p : ℤ) :
    (PreservesKernel.iso (HomologicalComplex.eval C (.down ℕ) 0)
        (P.rowCycleHomologyProjection p)).inv ≫
      (P.rowBoundariesComplexIso p).hom.f 0 ≫ (P.boundaryResolution p).π.f 0 =
        kernel.map ((P.bicomplex.X 0).homologyπ p) (A.homologyπ p)
          (cyclesMap P.rowZeroAugmentation p) (homologyMap P.rowZeroAugmentation p)
          (homologyπ_naturality P.rowZeroAugmentation p) := by
  apply (cancel_mono (kernel.ι (A.homologyπ p))).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι]
  have h := HomologicalComplex.congr_hom (P.cycleHorseshoe p).i_augmentation 0
  change (P.cycleHorseshoe p).i.f 0 ≫ (P.cycleResolution p).π.f 0 =
    (P.boundaryResolution p).π.f 0 ≫ kernel.ι (A.homologyπ p) at h
  rw [← h, ← Category.assoc (P.rowBoundariesComplexIso p).hom.f 0
    (P.cycleHorseshoe p).i.f 0 (P.cycleResolution p).π.f 0]
  have hi := HomologicalComplex.congr_hom (P.rowBoundariesComplexIso_hom_i p) 0
  change (P.rowBoundariesComplexIso p).hom.f 0 ≫ (P.cycleHorseshoe p).i.f 0 =
    (kernel.ι (P.rowCycleHomologyProjection p)).f 0 ≫ (P.rowCyclesComplexIso p).hom.f 0 at hi
  rw [hi, Category.assoc, ← P.rowCyclesIso_originalAugmentation]
  rw [← Category.assoc, PreservesKernel.iso_inv_ι]

end HomologicalComplex.IntegerCartanEilenberg.Data
