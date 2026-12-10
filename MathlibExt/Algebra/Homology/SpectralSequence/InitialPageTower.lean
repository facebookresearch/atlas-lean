/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Subobject.Lattice
public import MathlibExt.Algebra.Homology.SpectralSequence.InversePageTower

/-!
# Iterated page cycles in the initial page

Pulling back each native cycles inclusion gives a decreasing family of cycle
subobjects of the original page. Its projections to the actual subsequent
pages are epimorphisms, and their kernels give increasing boundary subobjects.
The resulting finite quotients identify with those same native page objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CategoryTheory.SpectralSequence

open Limits HomologicalComplex

universe uC vC

/-- One stage of the 5.2.8 tower at the spot `pq`: an object
`obj` (a chosen representative of `Z^{r₀+k}`), its inclusion
`incl` into the start-page term, and the projection `proj` to
the page-`(r₀ + k)` term, whose kernel represents `B^{r₀+k}`. -/
structure InitialPageStage {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) where
  /-- The stage object, a chosen representative of `Z^{r₀+k}`. -/
  obj : C
  /-- The inclusion of `obj` into the start-page term. -/
  incl : obj ⟶ (E.page (r₀ + (0 : ℕ)) (by omega)).X pq
  mono_incl : Mono incl
  /-- The projection from `obj` to the page-`(r₀ + k)` term,
  whose kernel represents `B^{r₀+k}`. -/
  proj : obj ⟶ (E.page (r₀ + k) (by omega)).X pq

/-- The 5.2.8 tower, by recursion on the page offset `k`: stage
`0` is the start-page term itself (`Z^{r₀} = E^{r₀}`,
`B^{r₀} = 0`, OCR 3226); stage `k + 1` is the pullback of the
cycles inclusion at page `r₀ + k` along `proj`, projecting to
page `r₀ + k + 1` through `homologyπ` and `E.iso` (Def
5.2.1(3): `E^{r+1} = H(E^r)`). -/
noncomputable def initialPageStage {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence C c r₀) (pq : κ) : ∀ k : ℕ, InitialPageStage E pq k
  | 0 =>
      { obj := (E.page (r₀ + (0 : ℕ)) (by omega)).X pq
        incl := 𝟙 _
        mono_incl := inferInstance
        proj := 𝟙 _ }
  | k + 1 =>
      let s := initialPageStage E pq k
      { obj := pullback s.proj ((E.page (r₀ + k) (by omega)).iCycles pq)
        incl := pullback.fst _ _ ≫ s.incl
        mono_incl := by have := s.mono_incl; infer_instance
        proj := pullback.snd _ _ ≫ (E.page (r₀ + k) (by omega)).homologyπ pq ≫
          (E.iso (r₀ + k) (r₀ + ((k + 1 : ℕ) : ℤ)) pq (by omega) (by omega)).hom }

/-- The subobject `Z^{r₀+k}` of the start-page term: the class
of the stage-`k` inclusion `incl`. -/
noncomputable def initialPageCycleSubobject {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    Subobject ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq) :=
  letI := (initialPageStage E pq k).mono_incl
  Subobject.mk (initialPageStage E pq k).incl

/-- The subobject `B^{r₀+k}` of the start-page term: the kernel
of the stage-`k` projection `proj`, read in the start page
through `incl`. -/
noncomputable def initialPageBoundarySubobject {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    Subobject ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq) :=
  letI := (initialPageStage E pq k).mono_incl
  Subobject.mk (kernel.ι (initialPageStage E pq k).proj ≫ (initialPageStage E pq k).incl)

/-- The `Z` tower is nested decreasing (OCR 3226): stage `k + 1`
includes into the start page through stage `k`, by the pullback
first projection. -/
theorem initialPageCycleSubobject_succ_le {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    initialPageCycleSubobject E pq (k + 1) ≤ initialPageCycleSubobject E pq k := by
  have := (initialPageStage E pq k).mono_incl
  have := (initialPageStage E pq (k + 1)).mono_incl
  exact Subobject.mk_le_mk_of_comm
    (pullback.fst (initialPageStage E pq k).proj
      ((E.page (r₀ + k) (by omega)).iCycles pq)) rfl

/-- The `Z` tower is antitone in the page offset. -/
theorem initialPageCycleSubobject_antitone {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence C c r₀) (pq : κ) :
    Antitone (initialPageCycleSubobject E pq) :=
  antitone_nat_of_succ_le (initialPageCycleSubobject_succ_le E pq)

/-- At each stage `B^{r₀+k} ⊆ Z^{r₀+k}` (OCR 3226): the boundary
subobject includes through the stage inclusion itself, by the
kernel inclusion. -/
theorem initialPageBoundarySubobject_le_initialPageCycleSubobject {C : Type uC} [Category.{vC} C]
    [Abelian C] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    initialPageBoundarySubobject E pq k ≤ initialPageCycleSubobject E pq k := by
  have := (initialPageStage E pq k).mono_incl
  exact Subobject.mk_le_mk_of_comm (kernel.ι (initialPageStage E pq k).proj) rfl

set_option backward.isDefEq.respectTransparency false in
/-- The `B` tower is nested increasing (OCR 3226).
Informal: `ker proj_k` lifts to stage `k + 1` through the
pullback (with zero cycles component) and lands in
`ker proj_{k+1}` there. Both lifts use the native universal properties.
The local transparency setting lets tactics identify the recursively defined
stage object with its chosen categorical pullback. -/
theorem initialPageBoundarySubobject_monotone {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence C c r₀) (pq : κ) :
    Monotone (initialPageBoundarySubobject E pq) := by
  apply monotone_nat_of_le_succ
  intro k
  have : Mono (initialPageStage E pq k).incl := (initialPageStage E pq k).mono_incl
  have : Mono (initialPageStage E pq (k + 1)).incl :=
    (initialPageStage E pq (k + 1)).mono_incl
  let f : kernel (initialPageStage E pq k).proj ⟶ (initialPageStage E pq (k + 1)).obj :=
    pullback.lift (kernel.ι (initialPageStage E pq k).proj) 0 (by simp)
  have f_snd : f ≫ pullback.snd (initialPageStage E pq k).proj
      ((E.page (r₀ + k) (by omega)).iCycles pq) = 0 :=
    pullback.lift_snd _ _ _
  have f_fst : f ≫ pullback.fst (initialPageStage E pq k).proj
      ((E.page (r₀ + k) (by omega)).iCycles pq) =
      kernel.ι (initialPageStage E pq k).proj :=
    pullback.lift_fst _ _ _
  have hf : f ≫ (initialPageStage E pq (k + 1)).proj = 0 := by
    change f ≫ pullback.snd _ _ ≫ _ ≫ _ = 0
    rw [← Category.assoc, ← Category.assoc, f_snd, zero_comp, zero_comp]
  let g := kernel.lift (initialPageStage E pq (k + 1)).proj f hf
  have g_ι : g ≫ kernel.ι (initialPageStage E pq (k + 1)).proj = f :=
    kernel.lift_ι _ _ _
  refine Subobject.mk_le_mk_of_comm g ?_
  change g ≫ kernel.ι (initialPageStage E pq (k + 1)).proj ≫
    (pullback.fst _ _ ≫ (initialPageStage E pq k).incl) =
      kernel.ι (initialPageStage E pq k).proj ≫ (initialPageStage E pq k).incl
  rw [← Category.assoc, g_ι, ← Category.assoc, f_fst]


/-- Each iterated cycle object maps epimorphically to its actual native page. -/
instance initialPageStage_proj_epi {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (S : SpectralSequence C c r₀) (i : κ) (k : ℕ) :
    Epi (initialPageStage S i k).proj := by
  induction k with
  | zero =>
      change Epi (𝟙 ((S.page (r₀ + (0 : ℕ)) (by omega)).X i))
      infer_instance
  | succ k ih =>
      letI : Epi (initialPageStage S i k).proj := ih
      change Epi (pullback.snd (initialPageStage S i k).proj
        ((S.page (r₀ + k) (by omega)).iCycles i) ≫
        (S.page (r₀ + k) (by omega)).homologyπ i ≫
          (S.iso (r₀ + k) (r₀ + ((k + 1 : ℕ) : ℤ)) i
            (by omega) (by omega)).hom)
      infer_instance

/-- The kernel quotient of an iterated cycle projection is its actual page. -/
def initialPageStageKernelQuotientIso {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (S : SpectralSequence C c r₀) (i : κ) (k : ℕ) :
    cokernel (kernel.ι (initialPageStage S i k).proj) ≅
      (S.page (r₀ + k) (by omega)).X i :=
  (cokernelIsCokernel (kernel.ι (initialPageStage S i k).proj)).coconePointUniqueUpToIso
    (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel (initialPageStage S i k).proj))

/-- The finite kernel-quotient comparison recovers the actual projection. -/
@[reassoc]
theorem initialPageStageKernelQuotientIso_π
    {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (S : SpectralSequence C c r₀) (i : κ) (k : ℕ) :
    cokernel.π (kernel.ι (initialPageStage S i k).proj) ≫
        (initialPageStageKernelQuotientIso S i k).hom =
      (initialPageStage S i k).proj :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (kernel.ι (initialPageStage S i k).proj))
    (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel (initialPageStage S i k).proj))
    WalkingParallelPair.one

/-- The quotient of the actual initial-page boundary and cycle subobjects is
canonically the same finite native page. -/
def initialPageSubobjectQuotientIso {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (S : SpectralSequence C c r₀) (i : κ) (k : ℕ) :
    cokernel (Subobject.ofLE (initialPageBoundarySubobject S i k)
      (initialPageCycleSubobject S i k)
      (initialPageBoundarySubobject_le_initialPageCycleSubobject S i k)) ≅
        (S.page (r₀ + k) (by omega)).X i := by
  let s := initialPageStage S i k
  letI : Mono s.incl := s.mono_incl
  let eB := Subobject.underlyingIso (kernel.ι s.proj ≫ s.incl)
  let eZ := Subobject.underlyingIso s.incl
  have hsquare :
      Subobject.ofLE (initialPageBoundarySubobject S i k)
          (initialPageCycleSubobject S i k)
          (initialPageBoundarySubobject_le_initialPageCycleSubobject S i k) ≫
        eZ.hom = eB.hom ≫ kernel.ι s.proj := by
    change Subobject.ofLE (Subobject.mk (kernel.ι s.proj ≫ s.incl))
        (Subobject.mk s.incl) (Subobject.mk_le_mk_of_comm (kernel.ι s.proj) rfl) ≫
      (Subobject.underlyingIso s.incl).hom =
        (Subobject.underlyingIso (kernel.ι s.proj ≫ s.incl)).hom ≫ kernel.ι s.proj
    rw [Subobject.ofLE_mk_le_mk_of_comm]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact cokernel.mapIso
      (Subobject.ofLE (initialPageBoundarySubobject S i k)
        (initialPageCycleSubobject S i k)
        (initialPageBoundarySubobject_le_initialPageCycleSubobject S i k))
      (kernel.ι s.proj) eB eZ hsquare ≪≫
    initialPageStageKernelQuotientIso S i k

/-- The first nontrivial recursive stage is the actual cycle object of
the start page, retaining both native pullback coordinates. -/
def initialPageStageOneCyclesIso {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (S : SpectralSequence C c r₀) (i : κ) :
    (initialPageStage S i 1).obj ≅ (S.page r₀ le_rfl).cycles i := by
  change pullback (𝟙 ((S.page r₀ le_rfl).X i)) ((S.page r₀ le_rfl).iCycles i) ≅ _
  refine
    { hom := pullback.snd _ _
      inv := pullback.lift ((S.page r₀ le_rfl).iCycles i) (𝟙 _) (by simp)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp,
        ← pullback.condition, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.comp_id]
  · rw [pullback.lift_snd]

/-- The first recursive Z-stage inclusion is the original start-page
cycle inclusion under the actual cycle-object comparison. -/
@[reassoc]
theorem initialPageStageOneCyclesIso_incl {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (S : SpectralSequence C c r₀) (i : κ) :
    (initialPageStageOneCyclesIso S i).hom ≫ (S.page r₀ le_rfl).iCycles i =
      (initialPageStage S i 1).incl := by
  change pullback.snd _ _ ≫ (S.page r₀ le_rfl).iCycles i = pullback.fst _ _ ≫ 𝟙 _
  simpa only [Category.comp_id] using pullback.condition.symm

/-- The first recursive stage projection is the actual start-page
homology projection followed by the same native next-page iso. -/
@[reassoc]
theorem initialPageStageOneCyclesIso_proj {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (S : SpectralSequence C c r₀) (i : κ) :
    (initialPageStageOneCyclesIso S i).hom ≫ (S.page r₀ le_rfl).homologyπ i ≫
        (S.iso r₀ (r₀ + 1) i rfl le_rfl).hom =
      (initialPageStage S i 1).proj := rfl

/-- The first recursive B-stage kernel is the actual kernel of the
start-page homology projection, through the original cycle/page isos. -/
def initialPageStageOneBoundaryKernelIso {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (S : SpectralSequence C c r₀) (i : κ) :
    kernel (initialPageStage S i 1).proj ≅ kernel ((S.page r₀ le_rfl).homologyπ i) :=
  kernel.mapIso (initialPageStage S i 1).proj ((S.page r₀ le_rfl).homologyπ i)
    (initialPageStageOneCyclesIso S i) (S.iso r₀ (r₀ + 1) i rfl le_rfl).symm (by
      rw [← initialPageStageOneCyclesIso_proj, Category.assoc,
        Iso.hom_inv_id, Category.comp_id])

/-- The first recursive B-stage inclusion retains the original kernel
and start-page cycle inclusion, rather than only its abstract quotient. -/
@[reassoc]
theorem initialPageStageOneBoundaryKernelIso_incl {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (S : SpectralSequence C c r₀) (i : κ) :
    (initialPageStageOneBoundaryKernelIso S i).hom ≫
        kernel.ι ((S.page r₀ le_rfl).homologyπ i) ≫ (S.page r₀ le_rfl).iCycles i =
      kernel.ι (initialPageStage S i 1).proj ≫ (initialPageStage S i 1).incl := by
  dsimp only [initialPageStageOneBoundaryKernelIso, kernel.mapIso, kernel.map]
  rw [← Category.assoc, kernel.lift_ι, Category.assoc,
    initialPageStageOneCyclesIso_incl]

/-- The first actual recursive Z-stage is exactly the native start-page
cycle subobject, with its original inclusion retained. -/
theorem initialPageCycleSubobject_one_eq {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (S : SpectralSequence C c r₀) (i : κ) :
    initialPageCycleSubobject S i 1 = Subobject.mk ((S.page r₀ le_rfl).iCycles i) := by
  letI := (initialPageStage S i 1).mono_incl
  exact Subobject.mk_eq_mk_of_comm _ _ (initialPageStageOneCyclesIso S i)
    (initialPageStageOneCyclesIso_incl S i)

/-- The first actual recursive B-stage is exactly the native kernel of
the start-page homology projection included through its original cycles. -/
theorem initialPageBoundarySubobject_one_eq {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (S : SpectralSequence C c r₀) (i : κ) :
    initialPageBoundarySubobject S i 1 =
      Subobject.mk (kernel.ι ((S.page r₀ le_rfl).homologyπ i) ≫
        (S.page r₀ le_rfl).iCycles i) := by
  letI := (initialPageStage S i 1).mono_incl
  exact Subobject.mk_eq_mk_of_comm _ _ (initialPageStageOneBoundaryKernelIso S i)
    (initialPageStageOneBoundaryKernelIso_incl S i)

/-- At every page offset, the actual next Z-stage is the preimage of
the actual page-cycle subobject under its original stage projection,
mapped into the start page through the original stage inclusion. -/
theorem initialPageCycleSubobject_succ_preimage {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (S : SpectralSequence C c r₀) (i : κ) (k : ℕ) :
    letI : Mono (initialPageStage S i k).incl := (initialPageStage S i k).mono_incl
    initialPageCycleSubobject S i (k + 1) =
      (Subobject.map (initialPageStage S i k).incl).obj
        ((Subobject.pullback (initialPageStage S i k).proj).obj
          (Subobject.mk ((S.page (r₀ + k) (by omega)).iCycles i))) := by
  letI : Mono (initialPageStage S i k).incl := (initialPageStage S i k).mono_incl
  have hp := Subobject.pullback_obj_mk
    ((IsPullback.of_hasPullback (initialPageStage S i k).proj
      ((S.page (r₀ + k) (by omega)).iCycles i)).flip)
  rw [hp, Subobject.map_mk]
  rfl

/-- Every actual B-stage is the kernel of its original page projection,
mapped into the start page through its actual Z-stage inclusion. -/
theorem initialPageBoundarySubobject_eq_map_kernel {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (S : SpectralSequence C c r₀) (i : κ) (k : ℕ) :
    letI : Mono (initialPageStage S i k).incl := (initialPageStage S i k).mono_incl
    initialPageBoundarySubobject S i k =
      (Subobject.map (initialPageStage S i k).incl).obj
        (Subobject.mk (kernel.ι (initialPageStage S i k).proj)) := by
  letI : Mono (initialPageStage S i k).incl := (initialPageStage S i k).mono_incl
  rw [Subobject.map_mk]
  rfl

/-- When the actual incoming differential vanishes, the two successive
initial-page boundary kernels agree through the original pullback maps.
This asserts boundary stabilization only, without regularity or outgoing
differential assumptions. -/
def initialPageBoundaryKernelSuccIsoOfIncomingZero
    {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (S : SpectralSequence C c r₀) (i : κ) (k : ℕ)
    (hin : ((S.page (r₀ + (k : ℤ)) (by omega)).sc i).f = 0) :
    kernel (initialPageStage S i k).proj ≅ kernel (initialPageStage S i (k + 1)).proj := by
  let s := initialPageStage S i k
  let t := initialPageStage S i (k + 1)
  let j := ((S.page (r₀ + (k : ℤ)) (by omega)).iCycles i)
  let ρ := S.inversePageOfIncomingZero
    (r₀ + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ)) i (by omega) (by omega) hin
  have hproj : t.proj ≫ ρ = pullback.fst s.proj j ≫ s.proj := by
    dsimp only [t, initialPageStage]
    rw [Category.assoc, Category.assoc,
      S.homologyπ_iso_inversePageOfIncomingZero
        (r₀ + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ)) i (by omega) (by omega) hin]
    exact (pullback.condition s.proj j).symm
  let u := pullback.lift (kernel.ι s.proj) 0 (by simp)
  have hu : u ≫ t.proj = 0 := by
    change u ≫ pullback.snd s.proj j ≫ _ ≫ _ = 0
    simp only [u, Category.assoc, pullback.lift_snd, zero_comp]
  let f := kernel.lift t.proj u hu
  have hv : (kernel.ι t.proj ≫ pullback.fst s.proj j) ≫ s.proj = 0 := by
    rw [Category.assoc, ← hproj, ← Category.assoc, kernel.condition, zero_comp]
  let g := kernel.lift s.proj (kernel.ι t.proj ≫ pullback.fst s.proj j) hv
  have hsnd : kernel.ι t.proj ≫ pullback.snd s.proj j = 0 := by
    apply (cancel_mono j).1
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hv, zero_comp]
  refine { hom := f, inv := g, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply (cancel_mono (kernel.ι s.proj)).1
    simp only [f, g, Category.assoc, kernel.lift_ι, u, pullback.lift_fst,
      Category.id_comp]
  · apply (cancel_mono (kernel.ι t.proj)).1
    apply pullback.hom_ext
    · simp only [f, g, Category.assoc, kernel.lift_ι, u, pullback.lift_fst,
        Category.id_comp]
    · simp only [f, g, Category.assoc, kernel.lift_ι, u, pullback.lift_snd,
        comp_zero, Category.id_comp, hsnd]

/-- The boundary-kernel successor comparison retains its original
inclusion into the same initial-page term. -/
@[reassoc]
theorem initialPageBoundaryKernelSuccIsoOfIncomingZero_inclusion
    {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (S : SpectralSequence C c r₀) (i : κ) (k : ℕ)
    (hin : ((S.page (r₀ + (k : ℤ)) (by omega)).sc i).f = 0) :
    (initialPageBoundaryKernelSuccIsoOfIncomingZero S i k hin).hom ≫
        kernel.ι (initialPageStage S i (k + 1)).proj ≫
          (initialPageStage S i (k + 1)).incl =
      kernel.ι (initialPageStage S i k).proj ≫ (initialPageStage S i k).incl := by
  dsimp only [initialPageBoundaryKernelSuccIsoOfIncomingZero]
  rw [← Category.assoc, kernel.lift_ι]
  change pullback.lift _ 0 _ ≫ pullback.fst _ _ ≫ _ = _
  rw [← Category.assoc, pullback.lift_fst]

/-- Actual incoming vanishing stabilizes the boundary subobject
through the same kernel iso and original inclusions. -/
theorem initialPageBoundarySubobject_succ_eq_of_incoming_zero
    {C : Type uC} [Category.{vC} C] [Abelian C]
    {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (S : SpectralSequence C c r₀) (i : κ) (k : ℕ)
    (hin : ((S.page (r₀ + (k : ℤ)) (by omega)).sc i).f = 0) :
    initialPageBoundarySubobject S i k = initialPageBoundarySubobject S i (k + 1) := by
  letI := (initialPageStage S i k).mono_incl
  letI := (initialPageStage S i (k + 1)).mono_incl
  exact Subobject.mk_eq_mk_of_comm _ _
    (initialPageBoundaryKernelSuccIsoOfIncomingZero S i k hin)
    (initialPageBoundaryKernelSuccIsoOfIncomingZero_inclusion S i k hin)

section InfiniteSubquotient

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [LocallySmall.{vC} C] [WellPowered.{vC} C] [HasWidePullbacks.{vC} C]
  [HasCoproducts.{vC} C]
  {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (S : SpectralSequence C c r₀) (i : κ)

/-- The actual infinite cycles are the intersection of the recursive
cycle subobjects in the same initial page. -/
def initialPageCyclesInfinity :
    Subobject ((S.page (r₀ + (0 : ℕ)) (by omega)).X i) :=
  ⨅ k, initialPageCycleSubobject S i k

/-- The actual infinite boundaries are the union of the recursive
boundary subobjects in that same initial page. -/
def initialPageBoundariesInfinity :
    Subobject ((S.page (r₀ + (0 : ℕ)) (by omega)).X i) :=
  ⨆ k, initialPageBoundarySubobject S i k

/-- Infinite boundaries include into infinite cycles through the
original nested finite stages, with no stability or regularity premise. -/
theorem initialPageBoundariesInfinity_le_cycles :
    initialPageBoundariesInfinity S i ≤ initialPageCyclesInfinity S i := by
  apply iSup_le
  intro k
  apply le_iInf
  intro l
  exact le_trans (initialPageBoundarySubobject_monotone S i (Nat.le_max_left k l))
    (le_trans (initialPageBoundarySubobject_le_initialPageCycleSubobject S i (max k l))
      (initialPageCycleSubobject_antitone S i (Nat.le_max_right k l)))

/-- The genuine infinite page is the quotient of the actual infinite
cycles by actual infinite boundaries of this same initial-page tower. -/
def initialPageInfinity : C :=
  cokernel (Subobject.ofLE (initialPageBoundariesInfinity S i)
    (initialPageCyclesInfinity S i) (initialPageBoundariesInfinity_le_cycles S i))

end InfiniteSubquotient

end CategoryTheory.SpectralSequence
