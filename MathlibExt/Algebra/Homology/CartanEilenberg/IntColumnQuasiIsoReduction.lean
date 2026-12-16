/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntAugmentationMaps
public import MathlibExt.Algebra.Homology.ShortComplex.MiddleQuasiIso
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Column augmentations from integer Cartan–Eilenberg resolution data

The boundary, cycle and homology columns form their canonical short exact
sequence. Its augmentation is induced by the original degree-zero row map.
The supplied ordinary boundary and homology resolutions therefore make the
cycle augmentation a quasi-isomorphism in every integer original degree.
The sequence from cycles through the original term to the next boundary
then makes each original column an ordinary projective resolution of that term.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

private def differentialToBoundaries (K : ChainComplex C ℤ) (i j : ℤ) :
    K.X i ⟶ K.boundaries j :=
  kernel.lift (K.homologyπ j) (K.toCycles i j) (K.toCycles_comp_homologyπ i j)

@[reassoc]
private theorem differentialToBoundaries_ι (K : ChainComplex C ℤ) (i j : ℤ) :
    differentialToBoundaries K i j ≫ kernel.ι (K.homologyπ j) = K.toCycles i j :=
  kernel.lift_ι _ _ _

@[reassoc]
private theorem differentialToBoundaries_ι_iCycles (K : ChainComplex C ℤ) (i j : ℤ) :
    differentialToBoundaries K i j ≫ kernel.ι (K.homologyπ j) ≫ K.iCycles j = K.d i j := by
  rw [← Category.assoc, differentialToBoundaries_ι, K.toCycles_i]

private theorem differentialToBoundaries_naturality {K L : ChainComplex C ℤ}
    (φ : K ⟶ L) (i j : ℤ) :
    φ.f i ≫ differentialToBoundaries L i j =
      differentialToBoundaries K i j ≫ boundariesMap φ j := by
  apply (cancel_mono (kernel.ι (L.homologyπ j))).1
  simp only [Category.assoc, differentialToBoundaries_ι, boundariesMap_ι,
    differentialToBoundaries_ι_assoc]
  apply (cancel_mono (L.iCycles j)).1
  simpa only [Category.assoc, cyclesMap_i, toCycles_i_assoc, toCycles_i] using
    φ.comm i j

private def incomingImageKernelIsoAt (K : ChainComplex C ℤ) (i j : ℤ)
    (hi : (ComplexShape.down ℤ).prev j = i) :
    Abelian.image (K.d i j) ≅ K.boundaries j :=
  eqToIso (congrArg (fun k : ℤ => Abelian.image (K.d k j)) hi).symm ≪≫
    incomingImageKernelIso K j

private theorem incomingImageKernelIsoAt_hom_ι (K : ChainComplex C ℤ) (i j : ℤ)
    (hi : (ComplexShape.down ℤ).prev j = i) :
    (incomingImageKernelIsoAt K i j hi).hom ≫ kernel.ι (K.homologyπ j) =
      boundaryCyclesMap K i j := by
  subst i
  simpa only [incomingImageKernelIsoAt, Iso.trans_hom, eqToIso_refl, Iso.refl_hom,
    Category.id_comp] using incomingImageKernelIso_hom_ι K j

/-- The original cycles and term map to the boundary kernel in the next
chain degree through the original differential. -/
def cyclesTermBoundariesSequence (K : ChainComplex C ℤ) (p : ℤ) : ShortComplex C :=
  ShortComplex.mk (K.iCycles p)
    (kernel.lift (K.homologyπ (p - 1)) (K.toCycles p (p - 1))
      (K.toCycles_comp_homologyπ p (p - 1))) (by
    apply zero_of_comp_mono (kernel.ι (K.homologyπ (p - 1)) ≫ K.iCycles (p - 1))
    simp only [Category.assoc, kernel.lift_ι_assoc, K.toCycles_i, K.iCycles_d])

/-- The native outgoing-image sequence identifies the actual boundary
kernel quotient, so this sequence is short exact for every integer degree. -/
theorem cyclesTermBoundariesSequence_shortExact (K : ChainComplex C ℤ) (p : ℤ) :
    (cyclesTermBoundariesSequence K p).ShortExact := by
  have hrel : (ComplexShape.down ℤ).Rel p (p - 1) :=
    ComplexShape.down_mk _ _ (sub_add_cancel p 1)
  have hp : (ComplexShape.down ℤ).prev (p - 1) = p :=
    (ComplexShape.down ℤ).prev_eq' hrel
  have hn : (ComplexShape.down ℤ).next p = p - 1 :=
    (ComplexShape.down ℤ).next_eq' hrel
  let e := incomingImageKernelIsoAt K p (p - 1) hp
  have he : Abelian.factorThruImage (K.d p (p - 1)) ≫ e.hom =
      kernel.lift (K.homologyπ (p - 1)) (K.toCycles p (p - 1))
        (K.toCycles_comp_homologyπ p (p - 1)) := by
    apply (cancel_mono (kernel.ι (K.homologyπ (p - 1)))).1
    rw [Category.assoc, incomingImageKernelIsoAt_hom_ι,
      factorThruImage_boundaryCyclesMap, kernel.lift_ι]
  let iso : cyclesImageSequence K p (p - 1) ≅ cyclesTermBoundariesSequence K p :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e
      (by
        change (𝟙 (K.cycles p)) ≫ K.iCycles p = K.iCycles p ≫ 𝟙 (K.X p)
        simp only [Category.id_comp, Category.comp_id])
      (by
        change (𝟙 (K.X p)) ≫
            kernel.lift (K.homologyπ (p - 1)) (K.toCycles p (p - 1))
              (K.toCycles_comp_homologyπ p (p - 1)) =
          Abelian.factorThruImage (K.d p (p - 1)) ≫ e.hom
        rw [Category.id_comp]
        exact he.symm)
  exact ShortComplex.shortExact_of_iso iso (cyclesImageSequence_shortExact K p (p - 1) hn)

end HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The original horizontal boundary kernels include in the native cycles
at every nonnegative resolution degree. -/
def hBoundariesToCycles
    (P : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (p : ℤ) : hBoundaries P p ⟶ hCycles P p where
  f n := kernel.ι (((P.flip).X (n : ℤ)).homologyπ p)
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    symm
    change (hBoundaries P p).d (j + 1) j ≫
        kernel.ι (((P.flip).X (j : ℤ)).homologyπ p) =
      kernel.ι (((P.flip).X ((j + 1 : ℕ) : ℤ)).homologyπ p) ≫
        cyclesMap ((P.flip).d ((j + 1 : ℕ) : ℤ) (j : ℤ)) p
    simpa only [hBoundaries, ChainComplex.of_d] using
      boundariesMap_ι ((P.flip).d ((j + 1 : ℕ) : ℤ) (j : ℤ)) p

/-- The native homology quotients form the map from the cycle column to
the horizontal homology column. -/
def hCyclesToHomology
    (P : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (p : ℤ) : hCycles P p ⟶ hHomologyCx P p where
  f n := ((P.flip).X (n : ℤ)).homologyπ p
  comm' i j _ := by
    symm
    change cyclesMap ((P.flip).d (i : ℤ) (j : ℤ)) p ≫
        ((P.flip).X (j : ℤ)).homologyπ p =
      ((P.flip).X (i : ℤ)).homologyπ p ≫
        homologyMap ((P.flip).d (i : ℤ) (j : ℤ)) p
    exact (natTransHomologyπ C (ComplexShape.down ℤ) p).naturality
      ((P.flip).d (i : ℤ) (j : ℤ))

/-- The actual boundary, cycle and homology columns, with their native
inclusion and quotient maps. -/
def hBoundariesCyclesHomologySequence
    (P : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (p : ℤ) : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk (hBoundariesToCycles P p) (hCyclesToHomology P p) (by
    ext n
    change kernel.ι (((P.flip).X (n : ℤ)).homologyπ p) ≫
      ((P.flip).X (n : ℤ)).homologyπ p = 0
    exact kernel.condition _)

/-- Degreewise kernel exactness and the native homology quotient give
short exactness of the entire column sequence. -/
theorem hBoundariesCyclesHomologySequence_shortExact
    (P : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (p : ℤ) : (hBoundariesCyclesHomologySequence P p).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  change (ShortComplex.kernelSequence (((P.flip).X (n : ℤ)).homologyπ p)).ShortExact
  exact ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _) inferInstance
    (by
      change Epi (((P.flip).X (n : ℤ)).homologyπ p)
      infer_instance)

/-- The cycle inclusion is a map into the actual original column. -/
def hCyclesToColumn
    (P : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (p : ℤ) : hCycles P p ⟶ colCx P p where
  f n := ((P.flip).X (n : ℤ)).iCycles p
  comm' i j _ := by
    symm
    change cyclesMap ((P.flip).d (i : ℤ) (j : ℤ)) p ≫
        ((P.flip).X (j : ℤ)).iCycles p =
      ((P.flip).X (i : ℤ)).iCycles p ≫ ((P.flip).d (i : ℤ) (j : ℤ)).f p
    exact cyclesMap_i ((P.flip).d (i : ℤ) (j : ℤ)) p

/-- The original horizontal differential maps each column term to the
actual boundary column one chain degree lower. -/
def hColumnToBoundaries
    (P : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (p : ℤ) : colCx P p ⟶ hBoundaries P (p - 1) where
  f n := kernel.lift (((P.flip).X (n : ℤ)).homologyπ (p - 1))
    (((P.flip).X (n : ℤ)).toCycles p (p - 1))
    (((P.flip).X (n : ℤ)).toCycles_comp_homologyπ p (p - 1))
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    symm
    change ((P.flip).d ((j + 1 : ℕ) : ℤ) (j : ℤ)).f p ≫
        HomologicalComplex.differentialToBoundaries ((P.flip).X (j : ℤ)) p (p - 1) =
      HomologicalComplex.differentialToBoundaries
        ((P.flip).X ((j + 1 : ℕ) : ℤ)) p (p - 1) ≫
        (hBoundaries P (p - 1)).d (j + 1) j
    simpa only [hBoundaries, ChainComplex.of_d] using
      HomologicalComplex.differentialToBoundaries_naturality
        ((P.flip).d ((j + 1 : ℕ) : ℤ) (j : ℤ)) p (p - 1)

/-- The literal cycles, original column and outgoing-boundary columns. -/
def hCyclesColumnBoundariesSequence
    (P : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (p : ℤ) : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk (hCyclesToColumn P p) (hColumnToBoundaries P p) (by
    ext n
    exact (cyclesTermBoundariesSequence ((P.flip).X (n : ℤ)) p).zero)

theorem hCyclesColumnBoundariesSequence_shortExact
    (P : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (p : ℤ) : (hCyclesColumnBoundariesSequence P p).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  change (cyclesTermBoundariesSequence ((P.flip).X (n : ℤ)) p).ShortExact
  exact cyclesTermBoundariesSequence_shortExact _ _

end HomologicalComplex₂

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)

/-- The boundary, cycle and homology sequence of the original complex,
placed in resolution degree zero. -/
def singleBoundaryCyclesHomologySequence (A : ChainComplex C ℤ) (p : ℤ) :
    ShortComplex (ChainComplex C ℕ) :=
  (ShortComplex.kernelSequence (A.homologyπ p)).map (ChainComplex.single₀ C)

theorem singleBoundaryCyclesHomologySequence_shortExact (A : ChainComplex C ℤ)
    (p : ℤ) : (singleBoundaryCyclesHomologySequence A p).ShortExact := by
  have h : (ShortComplex.kernelSequence (A.homologyπ p)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _) inferInstance (by
      change Epi (A.homologyπ p)
      infer_instance)
  exact h.map_of_exact (ChainComplex.single₀ C)

/-- The column diagram has the stored boundary and homology augmentations on the
outside and the cycle augmentation induced by the original row-zero map in the middle. -/
def boundaryCyclesHomologyAugmentation (p : ℤ) :
    hBoundariesCyclesHomologySequence Q.bicomplex p ⟶
      singleBoundaryCyclesHomologySequence A p where
  τ₁ := Q.boundariesAug p
  τ₂ := Q.cyclesAugmentation p
  τ₃ := Q.homologyAug p
  comm₁₂ := by
    apply (ChainComplex.toSingle₀Equiv (hBoundaries Q.bicomplex p) (A.cycles p)).injective
    apply Subtype.ext
    change (Q.boundariesAug p).f 0 ≫
        ((ChainComplex.single₀ C).map (kernel.ι (A.homologyπ p))).f 0 =
      (hBoundariesToCycles Q.bicomplex p).f 0 ≫ (Q.cyclesAugmentation p).f 0
    rw [Q.boundaries_aug_zero, Q.cyclesAugmentation_f_zero,
      ChainComplex.single₀_map_f_zero]
    exact boundariesMap_ι Q.aug p
  comm₂₃ := by
    apply (ChainComplex.toSingle₀Equiv (hCycles Q.bicomplex p) (A.homology p)).injective
    apply Subtype.ext
    change (Q.cyclesAugmentation p).f 0 ≫
        ((ChainComplex.single₀ C).map (A.homologyπ p)).f 0 =
      (hCyclesToHomology Q.bicomplex p).f 0 ≫ (Q.homologyAug p).f 0
    rw [Q.cyclesAugmentation_f_zero, Q.homology_aug_zero, ChainComplex.single₀_map_f_zero]
    exact (natTransHomologyπ C (ComplexShape.down ℤ) p).naturality Q.aug

/-- The stored boundary augmentation is a quasi-isomorphism because it
is the augmentation of the supplied ordinary projective resolution. -/
theorem quasiIso_boundariesAug (p : ℤ) : QuasiIso (Q.boundariesAug p) := by
  obtain ⟨R, hR, hπ⟩ := Q.boundaries_resolution p
  have hcast {K L Y : ChainComplex C ℕ} (h : K = L) (f : K ⟶ Y) :
      eqToHom h.symm ≫ f = h ▸ f := by
    cases h
    exact Category.id_comp f
  have hcomm : eqToHom hR.symm ≫ R.π = Q.boundariesAug p :=
    (hcast hR R.π).trans hπ
  rw [← hcomm]
  infer_instance

/-- For every integer original degree `p`, the stored homology augmentation
`Q.homologyAug p` is a quasi-isomorphism. -/
theorem quasiIso_homologyAug (p : ℤ) : QuasiIso (Q.homologyAug p) := by
  rw [← Q.homologyResolution_transport_π p]
  infer_instance

/-- Boundary and homology resolution data force the actual cycle
augmentation to be a quasi-isomorphism, without a cycle-resolution premise. -/
theorem quasiIso_cyclesAugmentation (p : ℤ) : QuasiIso (Q.cyclesAugmentation p) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₂
    (Q.boundaryCyclesHomologyAugmentation p)
    (hBoundariesCyclesHomologySequence_shortExact Q.bicomplex p)
    (singleBoundaryCyclesHomologySequence_shortExact A p)
    (Q.quasiIso_boundariesAug p) (Q.quasiIso_homologyAug p)

/-- The original cycles, term and outgoing-boundary sequence, placed in
resolution degree zero. -/
def singleCyclesColumnBoundariesSequence (A : ChainComplex C ℤ) (p : ℤ) :
    ShortComplex (ChainComplex C ℕ) :=
  (cyclesTermBoundariesSequence A p).map (ChainComplex.single₀ C)

theorem singleCyclesColumnBoundariesSequence_shortExact (A : ChainComplex C ℤ)
    (p : ℤ) : (singleCyclesColumnBoundariesSequence A p).ShortExact :=
  (cyclesTermBoundariesSequence_shortExact A p).map_of_exact (ChainComplex.single₀ C)

/-- The original cycle, column and boundary augmentations give the map
between the actual term-column sequences. -/
def cyclesColumnBoundariesAugmentation (p : ℤ) :
    hCyclesColumnBoundariesSequence Q.bicomplex p ⟶
      singleCyclesColumnBoundariesSequence A p where
  τ₁ := Q.cyclesAugmentation p
  τ₂ := Q.columnAugmentation p
  τ₃ := Q.boundariesAug (p - 1)
  comm₁₂ := by
    apply (ChainComplex.toSingle₀Equiv (hCycles Q.bicomplex p) (A.X p)).injective
    apply Subtype.ext
    change (Q.cyclesAugmentation p).f 0 ≫
        ((ChainComplex.single₀ C).map (A.iCycles p)).f 0 =
      (hCyclesToColumn Q.bicomplex p).f 0 ≫ (Q.columnAugmentation p).f 0
    rw [Q.cyclesAugmentation_f_zero, Q.columnAugmentation_f_zero,
      ChainComplex.single₀_map_f_zero]
    exact cyclesMap_i Q.aug p
  comm₂₃ := by
    apply (ChainComplex.toSingle₀Equiv (colCx Q.bicomplex p) (A.boundaries (p - 1))).injective
    apply Subtype.ext
    change (Q.columnAugmentation p).f 0 ≫
        ((ChainComplex.single₀ C).map
          (HomologicalComplex.differentialToBoundaries A p (p - 1))).f 0 =
      (hColumnToBoundaries Q.bicomplex p).f 0 ≫ (Q.boundariesAug (p - 1)).f 0
    rw [Q.columnAugmentation_f_zero, Q.boundaries_aug_zero, ChainComplex.single₀_map_f_zero]
    exact HomologicalComplex.differentialToBoundaries_naturality Q.aug p (p - 1)

/-- The supplied boundary and homology ordinary resolutions force the
actual column augmentation to be a quasi-isomorphism at every integer original degree. -/
theorem quasiIso_columnAugmentation (p : ℤ) : QuasiIso (Q.columnAugmentation p) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₂
    (Q.cyclesColumnBoundariesAugmentation p)
    (hCyclesColumnBoundariesSequence_shortExact Q.bicomplex p)
    (singleCyclesColumnBoundariesSequence_shortExact A p)
    (Q.quasiIso_cyclesAugmentation p) (Q.quasiIso_boundariesAug (p - 1))

/-- Each actual column, with its original augmentation and original
projective terms, is an ordinary projective resolution of the original term. -/
def columnResolution (p : ℤ) : ProjectiveResolution (A.X p) where
  complex := colCx Q.bicomplex p
  projective n := Q.projective p (n : ℤ)
  π := Q.columnAugmentation p
  quasiIso := Q.quasiIso_columnAugmentation p

@[simp]
theorem columnResolution_complex (p : ℤ) :
    (Q.columnResolution p).complex = colCx Q.bicomplex p := rfl

@[simp]
theorem columnResolution_π (p : ℤ) :
    (Q.columnResolution p).π = Q.columnAugmentation p := rfl

end CategoryTheory.CartanEilenbergResolutionInt
