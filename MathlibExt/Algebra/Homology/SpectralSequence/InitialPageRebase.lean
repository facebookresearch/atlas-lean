/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageTower
public import MathlibExt.CategoryTheory.Abelian.QuotientSubobjectFamily
public import MathlibExt.CategoryTheory.Subobject.MonoInf

/-!
# Rebase the actual initial-page tower

Moving the starting page retains every existing later page and
its native homology comparison. The original first successor cycle
object maps epimorphically to the new starting page, with its actual
first boundary kernel retained. Later cycle and boundary subobjects
are transported through that quotient, rather than by an isomorphism
of the original starting-page objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} {c : ℤ → ComplexShape I} {r₀ : ℤ}

/-- The same spectral sequence viewed from a later actual page. -/
def rebase (S : SpectralSequence C c r₀) (r : ℤ) (hr : r₀ ≤ r) : SpectralSequence C c r where
  page s hs := S.page s (le_trans hr hs)
  iso s s' i hss' hs := S.iso s s' i hss' (le_trans hr hs)

/-- The actual page morphism viewed from the same later page. -/
def rebaseHom {S T : SpectralSequence C c r₀} (f : S ⟶ T)
    (r : ℤ) (hr : r₀ ≤ r) : S.rebase r hr ⟶ T.rebase r hr where
  hom s hs := f.hom s (le_trans hr hs)
  comm s s' i hss' hs := f.comm s s' i hss' (le_trans hr hs)

private def pageCyclesIsoOfEq (S : SpectralSequence C c r₀) (i : I)
    (r s : ℤ) (h : r = s) (hr : r₀ ≤ r) (hs : r₀ ≤ s) :
    (S.page r hr).cycles i ≅ (S.page s hs).cycles i :=
  eqToIso (by subst s; rfl)

@[reassoc]
private theorem pageCyclesIsoOfEq_hom_i (S : SpectralSequence C c r₀) (i : I)
    (r s : ℤ) (h : r = s) (hr : r₀ ≤ r) (hs : r₀ ≤ s) :
    (pageCyclesIsoOfEq S i r s h hr hs).hom ≫ (S.page s hs).iCycles i =
      (S.page r hr).iCycles i ≫ (S.pageXIsoOfEq i r s h hr).hom := by
  subst s
  simp only [pageCyclesIsoOfEq, pageXIsoOfEq, eqToIso_refl,
    Iso.refl_hom, Category.id_comp, Category.comp_id]

@[reassoc]
private theorem pageCyclesIsoOfEq_inv_i (S : SpectralSequence C c r₀) (i : I)
    (r s : ℤ) (h : r = s) (hr : r₀ ≤ r) (hs : r₀ ≤ s) :
    (pageCyclesIsoOfEq S i r s h hr hs).inv ≫ (S.page r hr).iCycles i =
      (S.page s hs).iCycles i ≫ (S.pageXIsoOfEq i r s h hr).inv := by
  subst s
  simp only [pageCyclesIsoOfEq, pageXIsoOfEq, eqToIso_refl,
    Iso.refl_inv, Category.id_comp, Category.comp_id]

private def pageHomologyIsoOfEq (S : SpectralSequence C c r₀) (i : I)
    (r s : ℤ) (h : r = s) (hr : r₀ ≤ r) (hs : r₀ ≤ s) :
    (S.page r hr).homology i ≅ (S.page s hs).homology i :=
  eqToIso (by subst s; rfl)

@[reassoc]
private theorem pageCyclesIsoOfEq_hom_homologyπ (S : SpectralSequence C c r₀) (i : I)
    (r s : ℤ) (h : r = s) (hr : r₀ ≤ r) (hs : r₀ ≤ s) :
    (pageCyclesIsoOfEq S i r s h hr hs).hom ≫ (S.page s hs).homologyπ i =
      (S.page r hr).homologyπ i ≫ (pageHomologyIsoOfEq S i r s h hr hs).hom := by
  subst s
  simp only [pageCyclesIsoOfEq, pageHomologyIsoOfEq, eqToIso_refl,
    Iso.refl_hom, Category.id_comp, Category.comp_id]

@[reassoc]
private theorem pageCyclesIsoOfEq_inv_homologyπ (S : SpectralSequence C c r₀) (i : I)
    (r s : ℤ) (h : r = s) (hr : r₀ ≤ r) (hs : r₀ ≤ s) :
    (pageCyclesIsoOfEq S i r s h hr hs).inv ≫ (S.page r hr).homologyπ i =
      (S.page s hs).homologyπ i ≫ (pageHomologyIsoOfEq S i r s h hr hs).inv := by
  subst s
  simp only [pageCyclesIsoOfEq, pageHomologyIsoOfEq, eqToIso_refl,
    Iso.refl_inv, Category.id_comp, Category.comp_id]

@[reassoc]
private theorem pageHomologyIsoOfEq_inv_nextIso (S : SpectralSequence C c r₀) (i : I)
    (r s r' s' : ℤ) (h : r = s) (h' : r' = s')
    (hrr' : r + 1 = r') (hss' : s + 1 = s') (hr : r₀ ≤ r) (hs : r₀ ≤ s) :
    (pageHomologyIsoOfEq S i r s h hr hs).inv ≫
      (S.iso r r' i hrr' hr).hom ≫ (S.pageXIsoOfEq i r' s' h' (by omega)).hom =
        (S.iso s s' i hss' hs).hom := by
  subst s
  subst s'
  simp only [pageHomologyIsoOfEq, pageXIsoOfEq, eqToIso_refl,
    Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]

/-- The first actual cycle-stage quotient is the new starting
page, with the original projection and boundary kernel retained. -/
def firstRebaseQuotient (S : SpectralSequence C c r₀) (i : I) :
    (initialPageStage S i 1).obj ⟶ ((S.rebase (r₀ + 1) (by omega)).page (r₀ + 1)).X i :=
  (initialPageStage S i 1).proj

instance firstRebaseQuotient_epi (S : SpectralSequence C c r₀) (i : I) :
    Epi (firstRebaseQuotient S i) := by
  dsimp only [firstRebaseQuotient]
  infer_instance

/-- The first rebase quotient is the actual cokernel quotient of
the original first boundary, through the native stage projection law. -/
@[reassoc]
theorem firstRebaseQuotient_kernel_π (S : SpectralSequence C c r₀) (i : I) :
    cokernel.π (kernel.ι (firstRebaseQuotient S i)) ≫
      (initialPageStageKernelQuotientIso S i 1).hom = firstRebaseQuotient S i :=
  initialPageStageKernelQuotientIso_π S i 1

/-- The original later cycle stage expressed as the actual
inverse image of a rebased stage under the first cycle quotient. -/
def firstRebasePullbackStage (S : SpectralSequence C c r₀) (i : I) (k : ℕ) :
    InitialPageStage S i (k + 1) := by
  let T := S.rebase (r₀ + 1) (by omega)
  let s := initialPageStage S i 1
  let t := initialPageStage T i k
  refine
    { obj := pullback s.proj t.incl
      incl := pullback.fst _ _ ≫ s.incl
      mono_incl := by
        letI := t.mono_incl
        letI := s.mono_incl
        infer_instance
      proj := ?_ }
  exact pullback.snd _ _ ≫ t.proj ≫
    (S.pageXIsoOfEq i (r₀ + 1 + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega) (by omega)).hom

/-- At offset zero, the pullback model retains exactly the actual
first cycle-stage object and quotient. -/
def firstRebasePullbackStageZeroIso (S : SpectralSequence C c r₀) (i : I) :
    (firstRebasePullbackStage S i 0).obj ≅ (initialPageStage S i 1).obj := by
  let s := initialPageStage S i 1
  change pullback s.proj (𝟙 _) ≅ s.obj
  refine
    { hom := pullback.fst _ _
      inv := pullback.lift (𝟙 _) s.proj (by simp)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst,
      pullback.lift_snd, Category.comp_id, ← pullback.condition, Category.id_comp]
  · rw [pullback.lift_fst]

@[reassoc]
theorem firstRebasePullbackStageZeroIso_incl (S : SpectralSequence C c r₀) (i : I) :
    (firstRebasePullbackStageZeroIso S i).hom ≫ (initialPageStage S i 1).incl =
      (firstRebasePullbackStage S i 0).incl := rfl

@[reassoc]
theorem firstRebasePullbackStageZeroIso_proj (S : SpectralSequence C c r₀) (i : I) :
    (firstRebasePullbackStageZeroIso S i).hom ≫ (initialPageStage S i 1).proj =
      (firstRebasePullbackStage S i 0).proj := by
  change pullback.fst _ _ ≫ (initialPageStage S i 1).proj =
    pullback.snd _ _ ≫ (𝟙 _) ≫ (S.pageXIsoOfEq i _ _ (by omega) (by omega)).hom
  simp only [pageXIsoOfEq, eqToIso_refl, Iso.refl_hom, Category.comp_id]
  exact pullback.condition

private def pullbackNestedCycleIso
    {A₀ B₀ T₀ D₀ U₀ : C} (q : A₀ ⟶ B₀) (j : T₀ ⟶ B₀) (p : T₀ ⟶ D₀)
    (ι : U₀ ⟶ D₀) :
    pullback (pullback.snd q j ≫ p) ι ≅
      pullback q (pullback.fst p ι ≫ j) := by
  let h : pullback (pullback.snd q j ≫ p) ι ⟶ pullback p ι :=
    pullback.lift (pullback.fst _ _ ≫ pullback.snd q j) (pullback.snd _ _)
      (by simpa only [Category.assoc] using pullback.condition)
  let f := pullback.lift (pullback.fst _ _ ≫ pullback.fst q j) h (by
    rw [h, pullback.lift_fst, Category.assoc, ← pullback.condition, ← Category.assoc])
  let a : pullback q (pullback.fst p ι ≫ j) ⟶ pullback q j :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst p ι)
      (by simpa only [Category.assoc] using pullback.condition)
  let g := pullback.lift a (pullback.snd _ _ ≫ pullback.snd p ι) (by
    rw [a, pullback.lift_snd, Category.assoc, pullback.condition])
  refine ⟨f, g, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp only [f, g, h, a, Category.assoc,
        pullback.lift_fst, pullback.lift_snd, Category.comp_id]
    · simp only [f, g, h, a, Category.assoc, pullback.lift_fst,
        pullback.lift_snd, Category.comp_id]
  · apply pullback.hom_ext
    · simp only [f, g, h, a, Category.assoc, pullback.lift_fst,
        pullback.lift_snd, Category.comp_id]
    · apply pullback.hom_ext <;> simp only [f, g, h, a, Category.assoc,
        pullback.lift_fst, pullback.lift_snd, Category.comp_id]

@[reassoc]
private theorem pullbackNestedCycleIso_hom_fst
    {A₀ B₀ T₀ D₀ U₀ : C} (q : A₀ ⟶ B₀) (j : T₀ ⟶ B₀) (p : T₀ ⟶ D₀) (z : U₀ ⟶ D₀) :
    (pullbackNestedCycleIso q j p z).hom ≫ pullback.fst q (pullback.fst p z ≫ j) =
      pullback.fst (pullback.snd q j ≫ p) z ≫ pullback.fst q j := by
  simp only [pullbackNestedCycleIso, pullback.lift_fst]

@[reassoc]
private theorem pullbackNestedCycleIso_hom_snd_snd
    {A₀ B₀ T₀ D₀ U₀ : C} (q : A₀ ⟶ B₀) (j : T₀ ⟶ B₀) (p : T₀ ⟶ D₀) (z : U₀ ⟶ D₀) :
    (pullbackNestedCycleIso q j p z).hom ≫ pullback.snd q (pullback.fst p z ≫ j) ≫
      pullback.snd p z = pullback.snd (pullback.snd q j ≫ p) z := by
  simp only [pullbackNestedCycleIso, Category.assoc, pullback.lift_snd,
    pullback.lift_snd_assoc]

/-- The successor of the rebased pullback model is its next actual
pullback stage. Only the existing page index equality is transported. -/
def firstRebasePullbackStageSuccessorIso (S : SpectralSequence C c r₀) (i : I) (k : ℕ) :
    pullback (firstRebasePullbackStage S i k).proj
      ((S.page (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).iCycles i) ≅
        (firstRebasePullbackStage S i (k + 1)).obj := by
  let T := S.rebase (r₀ + 1) (by omega)
  let s := initialPageStage S i 1
  let t := initialPageStage T i k
  have hpage : r₀ + 1 + (k : ℤ) = r₀ + ((k + 1 : ℕ) : ℤ) := by omega
  change pullback (pullback.snd s.proj t.incl ≫ t.proj ≫
      (S.pageXIsoOfEq i _ _ hpage (by omega)).hom) _ ≅
    pullback s.proj (pullback.fst t.proj ((T.page (r₀ + 1 + (k : ℤ)) (by omega)).iCycles i) ≫ t.incl)
  let ep := S.pageXIsoOfEq i _ _ hpage (by omega)
  let ez := pageCyclesIsoOfEq S i _ _ hpage (by omega) (by omega)
  let m := pullback.map
    (pullback.snd s.proj t.incl ≫ t.proj ≫ ep.hom)
    ((S.page (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).iCycles i)
    (pullback.snd s.proj t.incl ≫ t.proj)
    ((T.page (r₀ + 1 + (k : ℤ)) (by omega)).iCycles i)
    (𝟙 _) ez.inv ep.inv (by simp only [Category.id_comp, Category.assoc,
      ep.hom_inv_id, Category.comp_id])
    (pageCyclesIsoOfEq_inv_i S i _ _ hpage (by omega) (by omega)).symm
  letI : IsIso m := by dsimp only [m]; infer_instance
  exact asIso m ≪≫ pullbackNestedCycleIso s.proj t.incl t.proj _

@[reassoc]
private theorem firstRebasePullbackStageSuccessorIso_incl
    (S : SpectralSequence C c r₀) (i : I) (k : ℕ) :
    (firstRebasePullbackStageSuccessorIso S i k).hom ≫
      (firstRebasePullbackStage S i (k + 1)).incl =
    pullback.fst (firstRebasePullbackStage S i k).proj
      ((S.page (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).iCycles i) ≫
        (firstRebasePullbackStage S i k).incl := by
  simp only [firstRebasePullbackStageSuccessorIso, firstRebasePullbackStage,
    Iso.trans_hom, asIso_hom, Category.assoc, pullbackNestedCycleIso_hom_fst,
    pullback.map, pullback.lift_fst, Category.id_comp]

@[reassoc]
private theorem firstRebasePullbackStageSuccessorIso_proj
    (S : SpectralSequence C c r₀) (i : I) (k : ℕ) :
    (firstRebasePullbackStageSuccessorIso S i k).hom ≫
      (firstRebasePullbackStage S i (k + 1)).proj =
    pullback.snd (firstRebasePullbackStage S i k).proj
      ((S.page (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).iCycles i) ≫
        (S.page (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).homologyπ i ≫
          (S.iso (r₀ + ((k + 1 : ℕ) : ℤ))
            (r₀ + ((k + 2 : ℕ) : ℤ)) i (by omega) (by omega)).hom := by
  simp only [firstRebasePullbackStageSuccessorIso, firstRebasePullbackStage,
    Iso.trans_hom, asIso_hom, Category.assoc,
    pullbackNestedCycleIso_hom_snd_snd, pullback.map, pullback.lift_snd]
  rw [pageCyclesIsoOfEq_inv_homologyπ, Category.assoc,
    pageHomologyIsoOfEq_inv_nextIso]

/-- The actual original stage agrees with the rebased pullback
model at every offset, retaining its initial inclusion and later-page
projection. This is a finite-stage recursion comparison. -/
def firstRebaseStageComparison (S : SpectralSequence C c r₀) (i : I) :
    ∀ k : ℕ, Σ' e : (initialPageStage S i (k + 1)).obj ≅
        (firstRebasePullbackStage S i k).obj,
      e.hom ≫ (firstRebasePullbackStage S i k).incl = (initialPageStage S i (k + 1)).incl ∧
      e.hom ≫ (firstRebasePullbackStage S i k).proj = (initialPageStage S i (k + 1)).proj
  | 0 =>
      ⟨(firstRebasePullbackStageZeroIso S i).symm,
        (by rw [← firstRebasePullbackStageZeroIso_incl, Iso.inv_hom_id_assoc]),
        (by rw [← firstRebasePullbackStageZeroIso_proj, Iso.inv_hom_id_assoc])⟩
  | k + 1 => by
      let a := firstRebaseStageComparison S i k
      let s := initialPageStage S i (k + 1)
      let t := firstRebasePullbackStage S i k
      let z := (S.page (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).iCycles i
      let m := pullback.map s.proj z t.proj z a.1.hom (𝟙 _) (𝟙 _)
        (by simpa only [Category.comp_id] using a.2.2.symm) (by simp)
      letI : IsIso m := by dsimp only [m]; infer_instance
      let b := firstRebasePullbackStageSuccessorIso S i k
      let e := asIso m ≪≫ b
      refine ⟨e, ?_, ?_⟩
      · rw [e, Iso.trans_hom, Category.assoc, firstRebasePullbackStageSuccessorIso_incl]
        simp only [asIso_hom, m, pullback.map, pullback.lift_fst,
          Category.assoc, a.2.1]
        rfl
      · rw [e, Iso.trans_hom, Category.assoc, firstRebasePullbackStageSuccessorIso_proj]
        simp only [asIso_hom, m, pullback.map, pullback.lift_snd,
          Category.assoc, Category.id_comp]
        rfl

/-- The original later cycle subobject is the actual saturated
pullback of the rebased cycle subobject, mapped through the first
cycle inclusion into the original starting page. -/
theorem initialPageCycleSubobject_firstRebase (S : SpectralSequence C c r₀) (i : I) (k : ℕ) :
    initialPageCycleSubobject S i (k + 1) =
      (Subobject.map (initialPageStage S i 1).incl).obj
        ((Subobject.pullback (firstRebaseQuotient S i)).obj
          (initialPageCycleSubobject (S.rebase (r₀ + 1) (by omega)) i k)) := by
  letI := (initialPageStage S i 1).mono_incl
  let T := S.rebase (r₀ + 1) (by omega)
  let t := initialPageStage T i k
  letI := t.mono_incl
  rw [Subobject.pullback_obj_mk (IsPullback.of_hasPullback (firstRebaseQuotient S i) t.incl).flip,
    Subobject.map_mk]
  exact Subobject.mk_eq_mk_of_comm _ _ (firstRebaseStageComparison S i k).1
    (firstRebaseStageComparison S i k).2.1

private def kernelPullbackProjectionIso
    {A₀ B₀ T₀ D₀ : C} (q : A₀ ⟶ B₀) (j : T₀ ⟶ B₀) (p : T₀ ⟶ D₀) :
    kernel (pullback.snd q j ≫ p) ≅ pullback q (kernel.ι p ≫ j) := by
  let h : kernel (pullback.snd q j ≫ p) ⟶ kernel p :=
    kernel.lift p (kernel.ι (pullback.snd q j ≫ p) ≫ pullback.snd q j)
      (by rw [Category.assoc, kernel.condition])
  let f := pullback.lift
    (kernel.ι (pullback.snd q j ≫ p) ≫ pullback.fst q j) h (by
      rw [h, Category.assoc, kernel.lift_ι_assoc,
        ← Category.assoc, pullback.condition, Category.assoc])
  let a : pullback q (kernel.ι p ≫ j) ⟶ pullback q j :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ kernel.ι p)
      (by simpa only [Category.assoc] using pullback.condition)
  let g := kernel.lift (pullback.snd q j ≫ p) a (by
    rw [Category.assoc, a, pullback.lift_snd_assoc, kernel.condition, comp_zero])
  refine ⟨f, g, ?_, ?_⟩
  · apply (cancel_mono (kernel.ι (pullback.snd q j ≫ p))).1
    simp only [f, g, a, Category.assoc, kernel.lift_ι,
      pullback.lift_fst, pullback.lift_snd]
    apply pullback.hom_ext <;> simp only [f, g, h, a, Category.assoc,
      kernel.lift_ι_assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id]
  · apply pullback.hom_ext
    · simp only [f, g, h, a, Category.assoc, kernel.lift_ι_assoc,
        pullback.lift_fst, pullback.lift_snd, Category.comp_id]
    · apply (cancel_mono (kernel.ι p)).1
      simp only [f, g, h, a, Category.assoc, kernel.lift_ι_assoc,
        pullback.lift_fst, pullback.lift_snd, Category.id_comp]

/-- The original later boundary subobject is the actual saturated
pullback of the rebased boundary kernel, with both projections and
the initial inclusion retained. -/
theorem initialPageBoundarySubobject_firstRebase (S : SpectralSequence C c r₀) (i : I) (k : ℕ) :
    initialPageBoundarySubobject S i (k + 1) =
      (Subobject.map (initialPageStage S i 1).incl).obj
        ((Subobject.pullback (firstRebaseQuotient S i)).obj
          (initialPageBoundarySubobject (S.rebase (r₀ + 1) (by omega)) i k)) := by
  letI := (initialPageStage S i 1).mono_incl
  let T := S.rebase (r₀ + 1) (by omega)
  let t := initialPageStage T i k
  letI := t.mono_incl
  let a := firstRebaseStageComparison S i k
  let eK := kernel.mapIso (initialPageStage S i (k + 1)).proj
    (firstRebasePullbackStage S i k).proj a.1 (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id] using a.2.2.symm)
  let s := initialPageStage S i 1
  let t' := firstRebasePullbackStage S i k
  let eP := S.pageXIsoOfEq i (r₀ + 1 + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega) (by omega)
  let eK' := kernel.mapIso t'.proj (pullback.snd s.proj t.incl ≫ t.proj)
    (Iso.refl _) eP.symm (by simp only [firstRebasePullbackStage, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp])
  let ePull := kernelPullbackProjectionIso s.proj t.incl t.proj
  rw [initialPageBoundarySubobject_eq_map_kernel,
    initialPageBoundarySubobject_eq_map_kernel]
  have hkernel := Subobject.pullback_obj_mk
    (IsPullback.of_hasPullback (firstRebaseQuotient S i)
      (kernel.ι t.proj ≫ t.incl)).flip
  rw [hkernel, Subobject.map_mk]
  apply Subobject.mk_eq_mk_of_comm _ _ (eK ≪≫ eK' ≪≫ ePull)
  simp only [firstRebasePullbackStage, kernel.mapIso_hom, kernel.map_ι_assoc,
    Iso.trans_hom, kernelPullbackProjectionIso, Category.assoc,
    kernel.lift_ι_assoc, pullback.lift_fst, pullback.lift_snd, a.2.1]

/-- The inverse-image cycle subobjects used in the rebase are
subobjects of the ACTUAL first cycle object, before mapping them into
the original first page. -/
def firstRebaseCycleSubobject (S : SpectralSequence C c r₀) (i : I) (k : ℕ) :
    Subobject (initialPageStage S i 1).obj :=
  let T := S.rebase (r₀ + 1) (by omega)
  (Subobject.pullback (firstRebaseQuotient S i)).obj (initialPageCycleSubobject T i k)

/-- The corresponding boundaries contain the actual kernel of
the first cycle quotient and retain the original rebased boundary
inclusion. -/
def firstRebaseBoundarySubobject (S : SpectralSequence C c r₀) (i : I) (k : ℕ) :
    Subobject (initialPageStage S i 1).obj :=
  let T := S.rebase (r₀ + 1) (by omega)
  (Subobject.pullback (firstRebaseQuotient S i)).obj (initialPageBoundarySubobject T i k)

theorem firstRebaseCycleSubobject_kernel_le (S : SpectralSequence C c r₀) (i : I) (k : ℕ) :
    Subobject.kernelSubobject (firstRebaseQuotient S i) ≤ firstRebaseCycleSubobject S i k := by
  apply Subobject.le_pullback_of_comm (firstRebaseQuotient S i) (0 : _ ⟶ _)
  simp only [zero_comp, Subobject.kernelSubobject_arrow_comp]

theorem firstRebaseBoundarySubobject_kernel_le (S : SpectralSequence C c r₀) (i : I) (k : ℕ) :
    Subobject.kernelSubobject (firstRebaseQuotient S i) ≤ firstRebaseBoundarySubobject S i k := by
  apply Subobject.le_pullback_of_comm (firstRebaseQuotient S i) (0 : _ ⟶ _)
  simp only [zero_comp, Subobject.kernelSubobject_arrow_comp]

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- The actual first-quotient image of all rebased inverse-image
cycles is the genuine rebased infinite-cycle subobject. -/
theorem firstRebaseCyclesInfinity_image (S : SpectralSequence C c r₀) (i : I) :
    (Subobject.«exists» (firstRebaseQuotient S i)).obj
      (⨅ k : ℕ, firstRebaseCycleSubobject S i k) =
        initialPageCyclesInfinity (S.rebase (r₀ + 1) (by omega)) i := by
  rw [Subobject.exists_iInf_of_kernel_le (firstRebaseQuotient S i)
    (P := firstRebaseCycleSubobject S i) (firstRebaseCycleSubobject_kernel_le S i)]
  apply iInf_congr
  intro k
  exact Subobject.exists_pullback_eq_of_epi _ _

/-- The actual first-quotient image of all rebased inverse-image
boundaries is the genuine rebased infinite-boundary subobject. -/
theorem firstRebaseBoundariesInfinity_image (S : SpectralSequence C c r₀) (i : I) :
    (Subobject.«exists» (firstRebaseQuotient S i)).obj
      (⨆ k : ℕ, firstRebaseBoundarySubobject S i k) =
        initialPageBoundariesInfinity (S.rebase (r₀ + 1) (by omega)) i := by
  rw [Subobject.exists_iSup]
  apply iSup_congr
  intro k
  exact Subobject.exists_pullback_eq_of_epi _ _

theorem initialPageCyclesInfinity_eq_successor_inf (S : SpectralSequence C c r₀) (i : I) :
    initialPageCyclesInfinity S i = ⨅ k : ℕ, initialPageCycleSubobject S i (k + 1) := by
  apply le_antisymm
  · exact le_iInf (fun k => iInf_le (initialPageCycleSubobject S i) (k + 1))
  · apply le_iInf
    intro k
    exact (iInf_le (fun j => initialPageCycleSubobject S i (j + 1)) k).trans
      (initialPageCycleSubobject_antitone S i (by omega))

theorem initialPageBoundariesInfinity_eq_successor_sup (S : SpectralSequence C c r₀) (i : I) :
    initialPageBoundariesInfinity S i = ⨆ k : ℕ, initialPageBoundarySubobject S i (k + 1) := by
  apply le_antisymm
  · apply iSup_le
    intro k
    exact (initialPageBoundarySubobject_monotone S i (show k ≤ k + 1 by omega)).trans
      (le_iSup (fun j => initialPageBoundarySubobject S i (j + 1)) k)
  · exact iSup_le (fun k => le_iSup (initialPageBoundarySubobject S i) (k + 1))

private theorem map_mono_nat_iInf {A B : C} (j : A ⟶ B) [Mono j]
    (P : ℕ → Subobject A) :
    (Subobject.map j).obj (⨅ k : ℕ, P k) = ⨅ k : ℕ, (Subobject.map j).obj (P k) :=
  Subobject.map_iInf_of_nonempty j P

/-- The original infinite cycles are the actual inclusion of the
saturated rebased inverse-image cycles into the original start page. -/
theorem initialPageCyclesInfinity_firstRebase (S : SpectralSequence C c r₀) (i : I) :
    initialPageCyclesInfinity S i =
      (Subobject.map (initialPageStage S i 1).incl).obj
        (⨅ k : ℕ, firstRebaseCycleSubobject S i k) := by
  letI := (initialPageStage S i 1).mono_incl
  rw [initialPageCyclesInfinity_eq_successor_inf, map_mono_nat_iInf]
  exact iInf_congr (fun k => initialPageCycleSubobject_firstRebase S i k)

/-- The original infinite boundaries are the actual inclusion of
the saturated rebased inverse-image boundaries, with first boundary
kernel retained. -/
theorem initialPageBoundariesInfinity_firstRebase (S : SpectralSequence C c r₀) (i : I) :
    initialPageBoundariesInfinity S i =
      (Subobject.map (initialPageStage S i 1).incl).obj
        (⨆ k : ℕ, firstRebaseBoundarySubobject S i k) := by
  letI := (initialPageStage S i 1).mono_incl
  rw [initialPageBoundariesInfinity_eq_successor_sup,
    ← Subobject.exists_iso_map, Subobject.exists_iSup]
  exact iSup_congr (fun k => initialPageBoundarySubobject_firstRebase S i k)

/-- The original infinite cycles are represented in the actual first-cycle
object, through the original mono ambient inclusion. -/
def firstRebaseCycleAmbientIso (S : SpectralSequence C c r₀) (i : I) :
    (initialPageCyclesInfinity S i : C) ≅
      ((⨅ k : ℕ, firstRebaseCycleSubobject S i k : Subobject _) : C) := by
  let j := (initialPageStage S i 1).incl
  letI : Mono j := (initialPageStage S i 1).mono_incl
  exact eqToIso (congrArg (fun x : Subobject _ => (x : C))
      (initialPageCyclesInfinity_firstRebase S i)) ≪≫
    Subobject.mappedSubobjectUnderlyingIso j _

def firstRebaseBoundaryAmbientIso (S : SpectralSequence C c r₀) (i : I) :
    (initialPageBoundariesInfinity S i : C) ≅
      ((⨆ k : ℕ, firstRebaseBoundarySubobject S i k : Subobject _) : C) := by
  let j := (initialPageStage S i 1).incl
  letI : Mono j := (initialPageStage S i 1).mono_incl
  exact eqToIso (congrArg (fun x : Subobject _ => (x : C))
      (initialPageBoundariesInfinity_firstRebase S i)) ≪≫
    Subobject.mappedSubobjectUnderlyingIso j _

@[reassoc]
theorem firstRebaseCycleAmbientIso_arrow (S : SpectralSequence C c r₀) (i : I) :
    (firstRebaseCycleAmbientIso S i).hom ≫
        (⨅ k : ℕ, firstRebaseCycleSubobject S i k).arrow ≫ (initialPageStage S i 1).incl =
      (initialPageCyclesInfinity S i).arrow := by
  simp only [firstRebaseCycleAmbientIso, Iso.trans_hom, Category.assoc,
    Subobject.mappedSubobjectUnderlyingIso_hom_arrow]
  exact Subobject.arrow_congr _ _ (initialPageCyclesInfinity_firstRebase S i)

@[reassoc]
theorem firstRebaseBoundaryAmbientIso_arrow (S : SpectralSequence C c r₀) (i : I) :
    (firstRebaseBoundaryAmbientIso S i).hom ≫
        (⨆ k : ℕ, firstRebaseBoundarySubobject S i k).arrow ≫ (initialPageStage S i 1).incl =
      (initialPageBoundariesInfinity S i).arrow := by
  simp only [firstRebaseBoundaryAmbientIso, Iso.trans_hom, Category.assoc,
    Subobject.mappedSubobjectUnderlyingIso_hom_arrow]
  exact Subobject.arrow_congr _ _ (initialPageBoundariesInfinity_firstRebase S i)

def firstRebaseCycleInfinityLift (S : SpectralSequence C c r₀) (i : I) :
    (initialPageCyclesInfinity S i : C) ⟶ (initialPageStage S i 1).obj :=
  (firstRebaseCycleAmbientIso S i).hom ≫ (⨅ k : ℕ, firstRebaseCycleSubobject S i k).arrow

@[reassoc]
theorem firstRebaseCycleInfinityLift_incl (S : SpectralSequence C c r₀) (i : I) :
    firstRebaseCycleInfinityLift S i ≫ (initialPageStage S i 1).incl =
      (initialPageCyclesInfinity S i).arrow :=
  firstRebaseCycleAmbientIso_arrow S i

def firstRebaseSaturatedCycleInfinityMap (S : SpectralSequence C c r₀) (i : I) :
    ((⨅ k : ℕ, firstRebaseCycleSubobject S i k : Subobject _) : C) ⟶
      (initialPageCyclesInfinity (S.rebase (r₀ + 1) (by omega)) i : C) :=
  Subobject.quotientRestriction (firstRebaseQuotient S i) _ ≫
    (eqToIso (congrArg (fun x : Subobject _ => (x : C))
      (firstRebaseCyclesInfinity_image S i))).hom

@[reassoc]
theorem firstRebaseSaturatedCycleInfinityMap_arrow (S : SpectralSequence C c r₀) (i : I) :
    firstRebaseSaturatedCycleInfinityMap S i ≫
        (initialPageCyclesInfinity (S.rebase (r₀ + 1) (by omega)) i).arrow =
      (⨅ k : ℕ, firstRebaseCycleSubobject S i k).arrow ≫ firstRebaseQuotient S i := by
  rw [firstRebaseSaturatedCycleInfinityMap, Category.assoc,
    Subobject.arrow_congr _ _ (firstRebaseCyclesInfinity_image S i),
    Subobject.quotientRestriction_arrow]

def firstRebaseCycleInfinityMap (S : SpectralSequence C c r₀) (i : I) :
    (initialPageCyclesInfinity S i : C) ⟶
      (initialPageCyclesInfinity (S.rebase (r₀ + 1) (by omega)) i : C) :=
  (firstRebaseCycleAmbientIso S i).hom ≫ firstRebaseSaturatedCycleInfinityMap S i

@[reassoc]
theorem firstRebaseCycleInfinityMap_arrow (S : SpectralSequence C c r₀) (i : I) :
    firstRebaseCycleInfinityMap S i ≫
        (initialPageCyclesInfinity (S.rebase (r₀ + 1) (by omega)) i).arrow =
      firstRebaseCycleInfinityLift S i ≫ firstRebaseQuotient S i := by
  rw [firstRebaseCycleInfinityMap, Category.assoc,
    firstRebaseSaturatedCycleInfinityMap_arrow]
  rfl

theorem firstRebaseSaturatedBoundaries_le_cycles (S : SpectralSequence C c r₀) (i : I) :
    (⨆ k : ℕ, firstRebaseBoundarySubobject S i k) ≤
      ⨅ k : ℕ, firstRebaseCycleSubobject S i k := by
  apply iSup_le
  intro j
  apply le_iInf
  intro k
  apply (Subobject.existsPullbackAdj (firstRebaseQuotient S i)).gc.monotone_u
  exact (initialPageBoundarySubobject_monotone (S.rebase (r₀ + 1) (by omega)) i
    (show j ≤ j + k by omega)).trans
      ((initialPageBoundarySubobject_le_initialPageCycleSubobject
        (S.rebase (r₀ + 1) (by omega)) i (j + k)).trans
          (initialPageCycleSubobject_antitone (S.rebase (r₀ + 1) (by omega)) i
            (show k ≤ j + k by omega)))

/-- The actual quotient of the saturated first-cycle subobjects
is the rebased genuine infinity quotient, through the earned quotient
cokernel map and its original projection square. -/
def firstRebaseSaturatedInfinityQuotientIso (S : SpectralSequence C c r₀) (i : I) :
    let B := ⨆ k : ℕ, firstRebaseBoundarySubobject S i k
    let Z := ⨅ k : ℕ, firstRebaseCycleSubobject S i k
    cokernel (Subobject.ofLE B Z (by
      apply iSup_le
      intro k
      apply le_iInf
      intro l
      exact (Subobject.existsPullbackAdj (firstRebaseQuotient S i)).gc.monotone_u
        ((initialPageBoundarySubobject_monotone (S.rebase (r₀ + 1) (by omega)) i
          (show k ≤ k + l by omega)).trans
        ((initialPageBoundarySubobject_le_initialPageCycleSubobject
          (S.rebase (r₀ + 1) (by omega)) i (k + l)).trans
          (initialPageCycleSubobject_antitone
            (S.rebase (r₀ + 1) (by omega)) i (show l ≤ k + l by omega))))) ≅
      initialPageInfinity (S.rebase (r₀ + 1) (by omega)) i := by
  let T := S.rebase (r₀ + 1) (by omega)
  let B := ⨆ k : ℕ, firstRebaseBoundarySubobject S i k
  let Z := ⨅ k : ℕ, firstRebaseCycleSubobject S i k
  have hBZ : B ≤ Z := firstRebaseSaturatedBoundaries_le_cycles S i
  have hK : Subobject.kernelSubobject (firstRebaseQuotient S i) ≤ B :=
    (firstRebaseBoundarySubobject_kernel_le S i 0).trans
      (le_iSup (firstRebaseBoundarySubobject S i) 0)
  let e := Subobject.quotientCokernelIso (firstRebaseQuotient S i) hBZ hK
  let eB := eqToIso (congrArg (fun x : Subobject _ => (x : C))
    (firstRebaseBoundariesInfinity_image S i))
  let eZ := eqToIso (congrArg (fun x : Subobject _ => (x : C))
    (firstRebaseCyclesInfinity_image S i))
  let e' := cokernel.mapIso (Subobject.quotientInclusion (firstRebaseQuotient S i) hBZ)
    (Subobject.ofLE _ _ (initialPageBoundariesInfinity_le_cycles T i)) eB eZ
    (by
      apply (cancel_mono (initialPageCyclesInfinity T i).arrow).1
      simp only [eB, eZ, Category.assoc, Subobject.quotientInclusion,
        Subobject.ofLE_arrow, Subobject.arrow_congr])
  exact e ≪≫ e'

/-- Rebase by one ACTUAL page without changing the genuine
infinite subquotient. The isomorphism is built from original stage
inclusions, saturated quotient-image transport and native cokernels. -/
def initialPageInfinityFirstRebaseIso (S : SpectralSequence C c r₀) (i : I) :
    initialPageInfinity S i ≅ initialPageInfinity (S.rebase (r₀ + 1) (by omega)) i := by
  let B := ⨆ k : ℕ, firstRebaseBoundarySubobject S i k
  let Z := ⨅ k : ℕ, firstRebaseCycleSubobject S i k
  let j := (initialPageStage S i 1).incl
  letI : Mono j := (initialPageStage S i 1).mono_incl
  have hB := initialPageBoundariesInfinity_firstRebase S i
  have hZ := initialPageCyclesInfinity_firstRebase S i
  let eB : (initialPageBoundariesInfinity S i : C) ≅ (B : C) :=
    firstRebaseBoundaryAmbientIso S i
  let eZ : (initialPageCyclesInfinity S i : C) ≅ (Z : C) :=
    firstRebaseCycleAmbientIso S i
  have hBZ : B ≤ Z := by
    have h := initialPageBoundariesInfinity_le_cycles S i
    rw [hB, hZ] at h
    exact (Subobject.exists_le_exists_iff_of_mono j B Z).1
      (by simpa only [Subobject.exists_iso_map] using h)
  have hw : Subobject.ofLE (initialPageBoundariesInfinity S i)
      (initialPageCyclesInfinity S i) (initialPageBoundariesInfinity_le_cycles S i) ≫ eZ.hom =
    eB.hom ≫ Subobject.ofLE B Z hBZ := by
    have hBA : eB.hom ≫ B.arrow ≫ j = (initialPageBoundariesInfinity S i).arrow := by
      exact firstRebaseBoundaryAmbientIso_arrow S i
    have hZA : eZ.hom ≫ Z.arrow ≫ j = (initialPageCyclesInfinity S i).arrow := by
      exact firstRebaseCycleAmbientIso_arrow S i
    apply (cancel_mono (Z.arrow ≫ j)).1
    calc
      (Subobject.ofLE _ _ _ ≫ eZ.hom) ≫ (Z.arrow ≫ j) =
          Subobject.ofLE _ _ _ ≫ (initialPageCyclesInfinity S i).arrow := by
            rw [Category.assoc, hZA]
      _ = (initialPageBoundariesInfinity S i).arrow := Subobject.ofLE_arrow _
      _ = (eB.hom ≫ Subobject.ofLE B Z hBZ) ≫ (Z.arrow ≫ j) := by
        rw [Category.assoc, ← Category.assoc (Subobject.ofLE B Z hBZ), Subobject.ofLE_arrow]
        exact hBA.symm
  exact cokernel.mapIso
      (Subobject.ofLE (initialPageBoundariesInfinity S i)
        (initialPageCyclesInfinity S i) (initialPageBoundariesInfinity_le_cycles S i))
      (Subobject.ofLE B Z hBZ) eB eZ hw ≪≫ firstRebaseSaturatedInfinityQuotientIso S i

@[reassoc]
theorem firstRebaseSaturatedInfinityQuotientIso_projection
    (S : SpectralSequence C c r₀) (i : I) :
    cokernel.π (Subobject.ofLE _ _ (firstRebaseSaturatedBoundaries_le_cycles S i)) ≫
        (firstRebaseSaturatedInfinityQuotientIso S i).hom =
      firstRebaseSaturatedCycleInfinityMap S i ≫
        cokernel.π (Subobject.ofLE _ _
          (initialPageBoundariesInfinity_le_cycles (S.rebase (r₀ + 1) (by omega)) i)) := by
  dsimp only [firstRebaseSaturatedInfinityQuotientIso, Iso.trans_hom]
  rw [← Category.assoc, Subobject.π_comp_quotientCokernelIso_hom,
    Category.assoc, cokernel.π_desc]
  rfl

/-- The genuine rebasing isomorphism has the actual first quotient as its
cycle projection factor. -/
@[reassoc]
theorem initialPageInfinityFirstRebaseIso_projection
    (S : SpectralSequence C c r₀) (i : I) :
    cokernel.π (Subobject.ofLE _ _ (initialPageBoundariesInfinity_le_cycles S i)) ≫
        (initialPageInfinityFirstRebaseIso S i).hom =
      firstRebaseCycleInfinityMap S i ≫
        cokernel.π (Subobject.ofLE _ _
          (initialPageBoundariesInfinity_le_cycles (S.rebase (r₀ + 1) (by omega)) i)) := by
  dsimp only [initialPageInfinityFirstRebaseIso, Iso.trans_hom]
  rw [← Category.assoc, cokernel.π_desc, Category.assoc,
    firstRebaseSaturatedInfinityQuotientIso_projection]
  rfl

end CategoryTheory.SpectralSequence
