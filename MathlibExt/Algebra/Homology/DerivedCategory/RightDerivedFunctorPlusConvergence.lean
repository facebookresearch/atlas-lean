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

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSpectralSequence
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSpectralSequence.E2
public import MathlibExt.Algebra.Homology.SpectralSequence.InversePageTower
public import MathlibExt.Algebra.Homology.SpectralObject.AbutmentFiltration
public import MathlibExt.Algebra.Homology.GenericSpectralSequenceMapCompatibility

/-!
# Convergence of the bounded-below right-derived truncation sequence

The native truncation spectral object gives the original cohomology of `RF(K)`
at its full interval. A lower bound on `K`, together with left t-exactness of
`RF`, makes each total-degree diagonal finite. The omitted endpoint intervals
then vanish, identifying the stable native pages with the actual restriction
kernel filtration on that cohomology.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CategoryTheory.Functor

open Limits ComposableArrows HomologicalComplex
open CategoryTheory.Abelian.SpectralObject SpectralSequenceDataCore

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- The decreasing filtration by the actual truncation restriction kernels.
In total degree `n`, filtration degree `p` uses the cut `n - p + 1`. -/
abbrev rightDerivedFunctorPlusFiltration (K : DerivedCategory.Plus C) (n p : ℤ) :
    Subobject ((DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj K)) :=
  (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalKernelFiltration n
    ((n - p + 1 : ℤ) : EInt)

theorem rightDerivedFunctorPlusFiltration_antitone (K : DerivedCategory.Plus C) (n : ℤ) :
    Antitone (F.rightDerivedFunctorPlusFiltration K n) := by
  intro p p' h
  exact (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalKernelFiltration_monotone
    n (show ((n - p' + 1 : ℤ) : EInt) ≤ ((n - p + 1 : ℤ) : EInt) by simp; omega)

/-- The associated graded of the actual cohomology filtration. -/
abbrev rightDerivedFunctorPlusGraded (K : DerivedCategory.Plus C) (n p : ℤ) : D :=
  (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalKernelGraded n
    (show ((n - (p + 1) + 1 : ℤ) : EInt) ≤ ((n - p + 1 : ℤ) : EInt) by simp; omega)

/-- A lower omitted interval vanishes when its upper cut lies below the
actual cohomological lower bound on `K`. -/
theorem isZero_rightDerivedFunctorPlus_lowerInterval
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (n i : ℤ) (hi : i ≤ b) :
    IsZero (((F.rightDerivedFunctorPlusSpectralObject K).H n).obj
      (mk₁ (homOfLE (show (⊥ : EInt) ≤ (i : EInt) from bot_le)))) := by
  have hz : IsZero ((DerivedCategory.Plus.TStructure.t.eTruncLT.obj (i : EInt)).obj K) :=
    DerivedCategory.Plus.TStructure.t.isZero_eTruncLT_obj_obj K b (i : EInt)
      (by simpa using hi)
  rw [F.rightDerivedFunctorPlusSpectralObject_H_obj K n ⊥ (i : EInt) bot_le]
  exact (DerivedCategory.Plus.homologyFunctor D n).map_isZero
    (F.rightDerivedFunctorPlus.map_isZero
      ((DerivedCategory.Plus.TStructure.t.eTruncGE.obj ⊥).map_isZero hz))

/-- An upper omitted interval has no cohomology below its lower cut. -/
theorem isZero_rightDerivedFunctorPlus_upperInterval
    (K : DerivedCategory.Plus C) (n i : ℤ) (hi : n < i) :
    IsZero (((F.rightDerivedFunctorPlusSpectralObject K).H n).obj
      (mk₁ (homOfLE (show (i : EInt) ≤ ⊤ from le_top)))) := by
  let L := (DerivedCategory.Plus.TStructure.t.eTruncGE.obj (i : EInt)).obj
    ((DerivedCategory.Plus.TStructure.t.eTruncLT.obj ⊤).obj K)
  letI : L.IsGE i :=
    DerivedCategory.Plus.TStructure.t.isGE_eTruncGE_obj_obj i (i : EInt) (le_refl _) _
  rw [F.rightDerivedFunctorPlusSpectralObject_H_obj K n (i : EInt) ⊤ le_top]
  exact F.isZero_rightDerivedFunctorPlus_homology_of_lt L i n hi

/-- The native middle interval vanishes below the cohomological bound. -/
theorem isZero_rightDerivedFunctorPlus_middle_of_below_bound
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (n q : ℤ) (hq : q < b) :
    IsZero (((F.rightDerivedFunctorPlusSpectralObject K).H n).obj
      (mk₁ (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)))) := by
  have hz : IsZero ((DerivedCategory.Plus.TStructure.t.eTruncLT.obj
      ((q + 1 : ℤ) : EInt)).obj K) :=
    DerivedCategory.Plus.TStructure.t.isZero_eTruncLT_obj_obj K b
      ((q + 1 : ℤ) : EInt) (by simp; omega)
  rw [F.rightDerivedFunctorPlusSpectralObject_H_obj K n (q : EInt)
    ((q + 1 : ℤ) : EInt) (by simp)]
  exact (DerivedCategory.Plus.homologyFunctor D n).map_isZero
    (F.rightDerivedFunctorPlus.map_isZero
      ((DerivedCategory.Plus.TStructure.t.eTruncGE.obj (q : EInt)).map_isZero hz))

/-- Negative outer degrees vanish in the native middle interval. -/
theorem isZero_rightDerivedFunctorPlus_middle_of_negative_outer
    (K : DerivedCategory.Plus C) (p q : ℤ) (hp : p < 0) :
    IsZero (((F.rightDerivedFunctorPlusSpectralObject K).H (p + q)).obj
      (mk₁ (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)))) := by
  let e := (F.rightDerivedFunctorPlusSpectralObject K).spectralSequenceFirstPageXIso
    coreE₂Cohomological (p, q) (q : EInt) ((q + 1 : ℤ) : EInt)
    (coreE₂Cohomological_i₁ (p, q)).symm
    (coreE₂Cohomological_i₂ (p, q)).symm
    (p + q) (coreE₂Cohomological_deg (p, q)).symm
  exact (Iso.isZero_iff e).mp
    (F.isZero_rightDerivedFunctorPlusSpectralSequenceE2_of_outer_lt_zero K p q hp)

/-- The actual native page, presented as its four truncation intervals. -/
def rightDerivedFunctorPlusPageIntervalIso
    (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    ((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).X (p, q) ≅
      (F.rightDerivedFunctorPlusSpectralObject K).E
        (homOfLE (show ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) by simp; omega))
        (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
        (homOfLE (show ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) by simp; omega))
        (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega) :=
  (F.rightDerivedFunctorPlusSpectralObject K).spectralSequencePageXIso
    coreE₂Cohomological r hr (p, q)
    ((q - r + 2 : ℤ) : EInt) (q : EInt) ((q + 1 : ℤ) : EInt)
    ((q + r - 1 : ℤ) : EInt) rfl rfl rfl rfl
    (p + q - 1) (p + q) (p + q + 1) rfl (by omega) (by omega)

/-- Negative outer degrees vanish on every actual native page. -/
theorem isZero_rightDerivedFunctorPlus_page_of_negative_outer
    (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) (hp : p < 0) :
    IsZero (((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).X (p, q)) := by
  apply (Iso.isZero_iff (F.rightDerivedFunctorPlusPageIntervalIso K r hr p q)).mpr
  exact (F.rightDerivedFunctorPlusSpectralObject K).isZero_E_of_isZero_H _ _ _
    (p + q - 1) (p + q) (p + q + 1)
    (F.isZero_rightDerivedFunctorPlus_middle_of_negative_outer K p q hp) (by omega) (by omega)

/-- Cohomological degrees below the bound vanish on every actual native page. -/
theorem isZero_rightDerivedFunctorPlus_page_of_below_bound
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b]
    (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) (hq : q < b) :
    IsZero (((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).X (p, q)) := by
  apply (Iso.isZero_iff (F.rightDerivedFunctorPlusPageIntervalIso K r hr p q)).mpr
  exact (F.rightDerivedFunctorPlusSpectralObject K).isZero_E_of_isZero_H _ _ _
    (p + q - 1) (p + q) (p + q + 1)
    (F.isZero_rightDerivedFunctorPlus_middle_of_below_bound K b (p + q) q hq)
    (by omega) (by omega)

/-- An incoming differential is zero once its source has negative outer degree. -/
theorem rightDerivedFunctorPlus_incoming_eq_zero
    (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) (hp : p < r) :
    (((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).sc (p, q)).f = 0 := by
  have hprev : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).prev (p, q) =
      (p - r, q + r - 1) :=
    (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).prev_eq' (by
      change (p - r, q + r - 1) + (r, 1 - r) = (p, q)
      ext <;> dsimp <;> omega)
  change ((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).d
    ((ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).prev (p, q)) (p, q) = 0
  rw [hprev]
  exact (F.isZero_rightDerivedFunctorPlus_page_of_negative_outer K r hr
    (p - r) (q + r - 1) (by omega)).eq_of_src _ _

/-- An outgoing differential is zero once its target lies below the bound. -/
theorem rightDerivedFunctorPlus_outgoing_eq_zero
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b]
    (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) (hq : q - r + 1 < b) :
    (((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).sc (p, q)).g = 0 := by
  have hnext : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).next (p, q) =
      (p + r, q - r + 1) :=
    (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).next_eq' (by
      change (p, q) + (r, 1 - r) = (p + r, q - r + 1)
      ext <;> dsimp <;> omega)
  change ((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).d
    (p, q) ((ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).next (p, q)) = 0
  rw [hnext]
  exact (F.isZero_rightDerivedFunctorPlus_page_of_below_bound K b r hr
    (p + r) (q - r + 1) hq).eq_of_tgt _ _

private def kernelGradedIsoOfIndicesEq
    (Y : Abelian.SpectralObject D EInt) (n : ℤ)
    {i₁ i₂ j₁ j₂ : EInt} (h : i₁ ≤ i₂) (h' : j₁ ≤ j₂)
    (hi : i₁ = j₁) (hj : i₂ = j₂) :
    Y.stableIntervalKernelGraded n h ≅ Y.stableIntervalKernelGraded n h' := by
  subst j₁
  subst j₂
  exact Iso.refl _

private theorem kernelGradedIsoOfIndicesEq_naturality
    {Y Z : Abelian.SpectralObject D EInt} (φ : Y ⟶ Z) (n : ℤ)
    {i₁ i₂ j₁ j₂ : EInt} (h : i₁ ≤ i₂) (h' : j₁ ≤ j₂)
    (hi : i₁ = j₁) (hj : i₂ = j₂) :
    φ.stableIntervalKernelGradedMap n h ≫ (kernelGradedIsoOfIndicesEq Z n h h' hi hj).hom =
      (kernelGradedIsoOfIndicesEq Y n h h' hi hj).hom ≫ φ.stableIntervalKernelGradedMap n h' := by
  subst j₁
  subst j₂
  simp only [kernelGradedIsoOfIndicesEq, Iso.refl_hom, Category.comp_id, Category.id_comp]

private theorem isoTrans_naturality
    {A₁ A₂ B₁ B₂ T₁ T₂ : D}
    {f : A₁ ⟶ A₂} {g : B₁ ⟶ B₂} {h : T₁ ⟶ T₂}
    (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) (t₁ : B₁ ≅ T₁) (t₂ : B₂ ≅ T₂)
    (he : f ≫ e₂.hom = e₁.hom ≫ g) (ht : g ≫ t₂.hom = t₁.hom ≫ h) :
    f ≫ (e₂ ≪≫ t₂).hom = (e₁ ≪≫ t₁).hom ≫ h := by
  simp only [Iso.trans_hom]
  rw [← Category.assoc, he, Category.assoc, ht, ← Category.assoc]

/-- Once the omitted endpoint intervals vanish, the actual page is the
associated graded of the actual `RF(K)` restriction filtration. -/
def rightDerivedFunctorPlusPageGradedIso
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b]
    (r : ℤ) (hr : 2 ≤ r) (p q : ℤ)
    (hleft : q - r + 2 ≤ b) (hright : p < r) :
    ((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).X (p, q) ≅
      F.rightDerivedFunctorPlusGraded K (p + q) p := by
  let Y := F.rightDerivedFunctorPlusSpectralObject K
  let e := Y.finiteIntervalKernelGradedIso (p + q)
    (show ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) by simp; omega)
    (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)
    (show ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) by simp; omega)
    (F.isZero_rightDerivedFunctorPlus_lowerInterval K b (p + q + 1) (q - r + 2) hleft)
    (F.isZero_rightDerivedFunctorPlus_upperInterval K (p + q - 1) (q + r - 1) (by omega))
  have hcut : p + q - p + 1 = q + 1 := by omega
  have hcut' : p + q - (p + 1) + 1 = q := by omega
  let indexIso {i₁ i₂ j₁ j₂ : EInt} (h : i₁ ≤ i₂) (h' : j₁ ≤ j₂)
      (hi : i₁ = j₁) (hj : i₂ = j₂) :
      Y.stableIntervalKernelGraded (p + q) h ≅
        Y.stableIntervalKernelGraded (p + q) h' := by
    subst j₁
    subst j₂
    exact Iso.refl _
  exact (F.rightDerivedFunctorPlusPageIntervalIso K r hr p q ≪≫ e) ≪≫
    indexIso
      (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)
      (show ((p + q - (p + 1) + 1 : ℤ) : EInt) ≤
        ((p + q - p + 1 : ℤ) : EInt) by simp)
      (congrArg (fun i : ℤ => (i : EInt)) hcut'.symm)
      (congrArg (fun i : ℤ => (i : EInt)) hcut.symm)

/-- The canonical starting page after all incoming differentials have vanished. -/
def rightDerivedFunctorPlusPageTowerStart (p : ℤ) : ℤ := max 2 (p + 1)

theorem rightDerivedFunctorPlusPageTower_incoming
    (K : DerivedCategory.Plus C) (p q : ℤ) (k : ℕ) :
    (((F.rightDerivedFunctorPlusSpectralSequence K).page
      (rightDerivedFunctorPlusPageTowerStart p + k) (by
        have h := le_max_left (2 : ℤ) (p + 1)
        dsimp [rightDerivedFunctorPlusPageTowerStart]
        omega)).sc (p, q)).f = 0 := by
  have h₂ : 2 ≤ rightDerivedFunctorPlusPageTowerStart p := le_max_left _ _
  have hp : p + 1 ≤ rightDerivedFunctorPlusPageTowerStart p := le_max_right _ _
  exact F.rightDerivedFunctorPlus_incoming_eq_zero K
    (rightDerivedFunctorPlusPageTowerStart p + k) (by omega) p q (by omega)

/-- The actual inverse page tower of the shared native truncation sequence. -/
def rightDerivedFunctorPlusPageTower (K : DerivedCategory.Plus C) (p q : ℤ) : ℕᵒᵖ ⥤ D :=
  (F.rightDerivedFunctorPlusSpectralSequence K).inversePageTower
    (rightDerivedFunctorPlusPageTowerStart p) (le_max_left _ _) (p, q)
    (F.rightDerivedFunctorPlusPageTower_incoming K p q)

/-- The first tower stage at which the outgoing differential is also zero. -/
def rightDerivedFunctorPlusPageTowerStableOffset (b p q : ℤ) : ℕ :=
  (q - b + 2 - rightDerivedFunctorPlusPageTowerStart p).toNat

theorem rightDerivedFunctorPlusPageTower_outgoing
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ) (k : ℕ)
    (hk : rightDerivedFunctorPlusPageTowerStableOffset b p q ≤ k) :
    (((F.rightDerivedFunctorPlusSpectralSequence K).page
      (rightDerivedFunctorPlusPageTowerStart p + k) (by
        have h := le_max_left (2 : ℤ) (p + 1)
        dsimp [rightDerivedFunctorPlusPageTowerStart]
        omega)).sc (p, q)).g = 0 := by
  have h₂ : 2 ≤ rightDerivedFunctorPlusPageTowerStart p := le_max_left _ _
  have hbound : q - b + 2 ≤ rightDerivedFunctorPlusPageTowerStart p + k := by
    dsimp [rightDerivedFunctorPlusPageTowerStableOffset] at hk
    omega
  exact F.rightDerivedFunctorPlus_outgoing_eq_zero K b
    (rightDerivedFunctorPlusPageTowerStart p + k) (by omega) p q (by omega)

/-- The lower bound derives limit existence for the actual inverse page tower. -/
theorem rightDerivedFunctorPlusPageTower_hasLimit
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ) :
    HasLimit (F.rightDerivedFunctorPlusPageTower K p q) :=
  (F.rightDerivedFunctorPlusSpectralSequence K).inversePageTower_hasLimit
    (rightDerivedFunctorPlusPageTowerStart p) (le_max_left _ _) (p, q)
    (F.rightDerivedFunctorPlusPageTower_incoming K p q)
    (rightDerivedFunctorPlusPageTowerStableOffset b p q)
    (fun k hk => F.rightDerivedFunctorPlusPageTower_outgoing K b p q k hk)

/-- The genuine limiting term of the actual shared spectral sequence. -/
def rightDerivedFunctorPlusPageInfinity
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ) : D := by
  letI := F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  exact limit (F.rightDerivedFunctorPlusPageTower K p q)

/-- The native limiting term is the actual cohomology associated graded.
The page bound is derived from the actual omitted-interval inequalities. -/
def rightDerivedFunctorPlusPageInfinityGradedIso
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (p q : ℤ) :
    F.rightDerivedFunctorPlusPageInfinity K b p q ≅
      F.rightDerivedFunctorPlusGraded K (p + q) p := by
  let a := rightDerivedFunctorPlusPageTowerStart p
  let N := rightDerivedFunctorPlusPageTowerStableOffset b p q
  have ha : 2 ≤ a := le_max_left _ _
  have hap : p + 1 ≤ a := le_max_right _ _
  have hR : q - b + 2 ≤ a + N := by
    dsimp [a, N, rightDerivedFunctorPlusPageTowerStableOffset]
    omega
  letI : HasLimit ((F.rightDerivedFunctorPlusSpectralSequence K).inversePageTower
      a ha (p, q) (F.rightDerivedFunctorPlusPageTower_incoming K p q)) := by
    simpa only [rightDerivedFunctorPlusPageTower, a] using
      F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  exact (F.rightDerivedFunctorPlusSpectralSequence K).inversePageInfinityIsoAt
      a ha (p, q) (F.rightDerivedFunctorPlusPageTower_incoming K p q) N
      (fun k hk => F.rightDerivedFunctorPlusPageTower_outgoing K b p q k hk) ≪≫
    F.rightDerivedFunctorPlusPageGradedIso K b (a + N) (by omega) p q (by omega) (by omega)

/-- Filtration degree zero is the whole actual abutment. -/
theorem rightDerivedFunctorPlusFiltration_zero
    (K : DerivedCategory.Plus C) (n : ℤ) :
    F.rightDerivedFunctorPlusFiltration K n 0 = ⊤ := by
  exact (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalKernelFiltration_eq_top
    n ((n - 0 + 1 : ℤ) : EInt)
    (F.isZero_rightDerivedFunctorPlus_upperInterval K n (n - 0 + 1) (by omega))

/-- The actual lower bound gives a zero endpoint on every total-degree diagonal. -/
theorem rightDerivedFunctorPlusFiltration_upperEndpoint
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] (n : ℤ) :
    F.rightDerivedFunctorPlusFiltration K n (n - b + 1) = ⊥ := by
  have hcut : n - (n - b + 1) + 1 = b := by omega
  dsimp only [rightDerivedFunctorPlusFiltration]
  rw [hcut]
  exact (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalKernelFiltration_eq_bot
    n (b : EInt) (F.isZero_rightDerivedFunctorPlus_lowerInterval K b n b (le_refl b))

/-- The constructed sequence has its ordinary-derived second page and
converges to the actual cohomology of `RF(K)`, with the actual finite
restriction-kernel filtration on each total-degree diagonal. -/
theorem rightDerivedFunctorPlus_spectralSequence_converges
    (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] :
    (∀ (p : ℕ) (q : ℤ), Nonempty
      (((F.rightDerivedFunctorPlusSpectralSequence K).page 2).X (p, q) ≅
        (F.rightDerived p).obj ((DerivedCategory.Plus.homologyFunctor C q).obj K))) ∧
    (∀ p q : ℤ, Nonempty (F.rightDerivedFunctorPlusPageInfinity K b p q ≅
      F.rightDerivedFunctorPlusGraded K (p + q) p)) ∧
    (∀ n : ℤ, F.rightDerivedFunctorPlusFiltration K n 0 = ⊤) ∧
    (∀ n : ℤ, F.rightDerivedFunctorPlusFiltration K n (n - b + 1) = ⊥) := by
  refine ⟨fun p q => ⟨F.rightDerivedFunctorPlusSpectralSequenceE2Iso K p q⟩,
    fun p q => ⟨F.rightDerivedFunctorPlusPageInfinityGradedIso K b p q⟩,
    F.rightDerivedFunctorPlusFiltration_zero K, ?_⟩
  exact F.rightDerivedFunctorPlusFiltration_upperEndpoint K b

variable {K L : DerivedCategory.Plus C}

/-- A morphism of derived objects induces the actual restriction-kernel map. -/
def rightDerivedFunctorPlusFiltrationMap (f : K ⟶ L) (n p : ℤ) :
    (F.rightDerivedFunctorPlusFiltration K n p : D) ⟶
      (F.rightDerivedFunctorPlusFiltration L n p : D) :=
  (F.rightDerivedFunctorPlusSpectralObjectFunctor.map f).stableIntervalKernelMap n
    ((n - p + 1 : ℤ) : EInt)

/-- The actual filtration map commutes with the structure map into `Hⁿ RF`. -/
@[reassoc]
theorem rightDerivedFunctorPlusFiltrationMap_arrow (f : K ⟶ L) (n p : ℤ) :
    F.rightDerivedFunctorPlusFiltrationMap f n p ≫
        (F.rightDerivedFunctorPlusFiltration L n p).arrow =
      (F.rightDerivedFunctorPlusFiltration K n p).arrow ≫
        (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) := by
  have hfull : ((F.rightDerivedFunctorPlusSpectralObjectFunctor.map f).hom n).app
      (mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) =
      (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) := rfl
  simpa only [rightDerivedFunctorPlusFiltrationMap, rightDerivedFunctorPlusFiltration,
    rightDerivedFunctorPlusSpectralObject, stableIntervalAbutment, stableIntervalFull,
    rightDerivedFunctorPlusSpectralObject_H_obj,
    Triangulated.TStructure.eTruncGE_obj_bot, Triangulated.TStructure.eTruncLT_obj_top,
    Functor.id_obj, hfull] using
    (F.rightDerivedFunctorPlusSpectralObjectFunctor.map f).stableIntervalKernelMap_arrow
      n ((n - p + 1 : ℤ) : EInt)

/-- Actual kernel maps commute with the decreasing filtration steps. -/
@[reassoc]
theorem rightDerivedFunctorPlusFiltrationMap_ordered (f : K ⟶ L) (n p : ℤ) :
    Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone K n
        (show p ≤ p + 1 by omega)) ≫
        F.rightDerivedFunctorPlusFiltrationMap f n p =
      F.rightDerivedFunctorPlusFiltrationMap f n (p + 1) ≫
        Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone L n
          (show p ≤ p + 1 by omega)) := by
  simpa only [rightDerivedFunctorPlusFiltrationMap, rightDerivedFunctorPlusFiltration,
    rightDerivedFunctorPlusSpectralObject, stableIntervalAbutment, stableIntervalFull,
    rightDerivedFunctorPlusSpectralObject_H_obj,
    Triangulated.TStructure.eTruncGE_obj_bot, Triangulated.TStructure.eTruncLT_obj_top,
    Functor.id_obj] using
    (F.rightDerivedFunctorPlusSpectralObjectFunctor.map f).stableIntervalKernelMap_ordered
      n (show ((n - (p + 1) + 1 : ℤ) : EInt) ≤ ((n - p + 1 : ℤ) : EInt) by simp; omega)

/-- The associated-graded map is induced by those same actual kernel maps. -/
def rightDerivedFunctorPlusGradedMap (f : K ⟶ L) (n p : ℤ) :
    F.rightDerivedFunctorPlusGraded K n p ⟶ F.rightDerivedFunctorPlusGraded L n p :=
  (F.rightDerivedFunctorPlusSpectralObjectFunctor.map f).stableIntervalKernelGradedMap
    n (show ((n - (p + 1) + 1 : ℤ) : EInt) ≤ ((n - p + 1 : ℤ) : EInt) by simp; omega)

/-- The genuine infinity map is induced by the same native spectral-object morphism. -/
def rightDerivedFunctorPlusPageInfinityMap (f : K ⟶ L) (b : ℤ)
    [K.IsGE b] [L.IsGE b] (p q : ℤ) :
    F.rightDerivedFunctorPlusPageInfinity K b p q ⟶
      F.rightDerivedFunctorPlusPageInfinity L b p q := by
  letI : HasLimit ((F.rightDerivedFunctorPlusSpectralSequence K).inversePageTower
      (rightDerivedFunctorPlusPageTowerStart p) (le_max_left _ _) (p, q)
      (F.rightDerivedFunctorPlusPageTower_incoming K p q)) := by
    simpa only [rightDerivedFunctorPlusPageTower] using
      F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  letI : HasLimit ((F.rightDerivedFunctorPlusSpectralSequence L).inversePageTower
      (rightDerivedFunctorPlusPageTowerStart p) (le_max_left _ _) (p, q)
      (F.rightDerivedFunctorPlusPageTower_incoming L p q)) := by
    simpa only [rightDerivedFunctorPlusPageTower] using
      F.rightDerivedFunctorPlusPageTower_hasLimit L b p q
  exact (F.rightDerivedFunctorPlusSpectralSequence K).inversePageInfinityMap
    (F.rightDerivedFunctorPlusSpectralSequenceMap f)
    (rightDerivedFunctorPlusPageTowerStart p) (le_max_left _ _) (p, q)
    (F.rightDerivedFunctorPlusPageTower_incoming K p q)
    (F.rightDerivedFunctorPlusPageTower_incoming L p q)

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- Stable-page comparisons commute with the actual shared sequence map and
the actual restriction-kernel graded map. -/
@[reassoc]
theorem rightDerivedFunctorPlusPageGradedIso_naturality
    (f : K ⟶ L) (b : ℤ) [K.IsGE b] [L.IsGE b]
    (r : ℤ) (hr : 2 ≤ r) (p q : ℤ)
    (hleft : q - r + 2 ≤ b) (hright : p < r) :
    ((F.rightDerivedFunctorPlusSpectralSequenceMap f).hom r hr).f (p, q) ≫
        (F.rightDerivedFunctorPlusPageGradedIso L b r hr p q hleft hright).hom =
      (F.rightDerivedFunctorPlusPageGradedIso K b r hr p q hleft hright).hom ≫
        F.rightDerivedFunctorPlusGradedMap f (p + q) p := by
  let Y := F.rightDerivedFunctorPlusSpectralObject K
  let Z := F.rightDerivedFunctorPlusSpectralObject L
  let φ := F.rightDerivedFunctorPlusSpectralObjectFunctor.map f
  let h₀₁ : ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) := by simp; omega
  let h₁₂ : (q : EInt) ≤ ((q + 1 : ℤ) : EInt) := by simp
  let h₂₃ : ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) := by simp; omega
  let eY := F.rightDerivedFunctorPlusPageIntervalIso K r hr p q
  let eZ := F.rightDerivedFunctorPlusPageIntervalIso L r hr p q
  let gY := Y.finiteIntervalKernelGradedIso (p + q) h₀₁ h₁₂ h₂₃
    (F.isZero_rightDerivedFunctorPlus_lowerInterval K b (p + q + 1) (q - r + 2) hleft)
    (F.isZero_rightDerivedFunctorPlus_upperInterval K (p + q - 1) (q + r - 1) (by omega))
  let gZ := Z.finiteIntervalKernelGradedIso (p + q) h₀₁ h₁₂ h₂₃
    (F.isZero_rightDerivedFunctorPlus_lowerInterval L b (p + q + 1) (q - r + 2) hleft)
    (F.isZero_rightDerivedFunctorPlus_upperInterval L (p + q - 1) (q + r - 1) (by omega))
  let eMap := φ.EMap (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
    (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega)
  have hpage : ((F.rightDerivedFunctorPlusSpectralSequenceMap f).hom r hr).f (p, q) ≫
      eZ.hom = eY.hom ≫ eMap := by
    simpa only [eY, eZ, eMap, φ, rightDerivedFunctorPlusPageIntervalIso,
      rightDerivedFunctorPlusSpectralSequence, rightDerivedFunctorPlusSpectralObject,
      CategoryTheory.Abelian.SpectralObject.spectralSequencePageXIso,
      CategoryTheory.Abelian.SpectralObject.spectralSequence,
      CategoryTheory.Abelian.SpectralObject.SpectralSequence.page,
      rightDerivedFunctorPlusSpectralSequenceMap_hom,
      rightDerivedFunctorPlusSpectralSequencePageMap,
      Hom.spectralSequencePageMap, Hom.pageMap] using
      φ.pageMapComponent_pageXIso_hom coreE₂Cohomological r hr (p, q)
        ((q - r + 2 : ℤ) : EInt) (q : EInt) ((q + 1 : ℤ) : EInt)
        ((q + r - 1 : ℤ) : EInt) rfl rfl rfl rfl
        (p + q - 1) (p + q) (p + q + 1) rfl (by omega) (by omega)
  have hgraded : eMap ≫ gZ.hom = gY.hom ≫ φ.stableIntervalKernelGradedMap
      (p + q) h₁₂ :=
    φ.finiteIntervalKernelGradedIso_naturality (p + q) h₀₁ h₁₂ h₂₃ _ _ _ _
  have hraw : ((F.rightDerivedFunctorPlusSpectralSequenceMap f).hom r hr).f (p, q) ≫
      (eZ ≪≫ gZ).hom = (eY ≪≫ gY).hom ≫
        φ.stableIntervalKernelGradedMap (p + q) h₁₂ := by
    simp only [Iso.trans_hom]
    rw [← Category.assoc, hpage, Category.assoc, hgraded, ← Category.assoc]
  have hcut : p + q - p + 1 = q + 1 := by omega
  have hcut' : p + q - (p + 1) + 1 = q := by omega
  let hcutLE : ((p + q - (p + 1) + 1 : ℤ) : EInt) ≤
      ((p + q - p + 1 : ℤ) : EInt) := by simp
  let tY := kernelGradedIsoOfIndicesEq Y (p + q) h₁₂ hcutLE
    (congrArg (fun i : ℤ => (i : EInt)) hcut'.symm)
    (congrArg (fun i : ℤ => (i : EInt)) hcut.symm)
  let tZ := kernelGradedIsoOfIndicesEq Z (p + q) h₁₂ hcutLE
    (congrArg (fun i : ℤ => (i : EInt)) hcut'.symm)
    (congrArg (fun i : ℤ => (i : EInt)) hcut.symm)
  have htransport : φ.stableIntervalKernelGradedMap (p + q) h₁₂ ≫ tZ.hom =
      tY.hom ≫ F.rightDerivedFunctorPlusGradedMap f (p + q) p :=
    kernelGradedIsoOfIndicesEq_naturality φ (p + q) h₁₂ hcutLE _ _
  simpa only [rightDerivedFunctorPlusPageGradedIso, kernelGradedIsoOfIndicesEq,
    Y, Z, eY, eZ, gY, gZ, tY, tZ, h₀₁, h₁₂, h₂₃, hcutLE] using
    isoTrans_naturality (eY ≪≫ gY) (eZ ≪≫ gZ) tY tZ hraw htransport

/-- The genuine infinity-to-graded comparison is natural on any common lower-bound domain. -/
@[reassoc]
theorem rightDerivedFunctorPlusPageInfinityGradedIso_naturality
    (f : K ⟶ L) (b : ℤ) [K.IsGE b] [L.IsGE b] (p q : ℤ) :
    F.rightDerivedFunctorPlusPageInfinityMap f b p q ≫
        (F.rightDerivedFunctorPlusPageInfinityGradedIso L b p q).hom =
      (F.rightDerivedFunctorPlusPageInfinityGradedIso K b p q).hom ≫
        F.rightDerivedFunctorPlusGradedMap f (p + q) p := by
  let a := rightDerivedFunctorPlusPageTowerStart p
  let N := rightDerivedFunctorPlusPageTowerStableOffset b p q
  have ha : 2 ≤ a := le_max_left _ _
  have hp : p + 1 ≤ a := le_max_right _ _
  have hR : q - b + 2 ≤ a + N := by
    dsimp [a, N, rightDerivedFunctorPlusPageTowerStableOffset]
    omega
  letI : HasLimit ((F.rightDerivedFunctorPlusSpectralSequence K).inversePageTower
      a ha (p, q) (F.rightDerivedFunctorPlusPageTower_incoming K p q)) := by
    simpa only [rightDerivedFunctorPlusPageTower, a] using
      F.rightDerivedFunctorPlusPageTower_hasLimit K b p q
  letI : HasLimit ((F.rightDerivedFunctorPlusSpectralSequence L).inversePageTower
      a ha (p, q) (F.rightDerivedFunctorPlusPageTower_incoming L p q)) := by
    simpa only [rightDerivedFunctorPlusPageTower, a] using
      F.rightDerivedFunctorPlusPageTower_hasLimit L b p q
  have hlimit := (F.rightDerivedFunctorPlusSpectralSequence K).inversePageInfinityIsoAt_naturality
    (F.rightDerivedFunctorPlusSpectralSequenceMap f) a ha (p, q)
    (F.rightDerivedFunctorPlusPageTower_incoming K p q)
    (F.rightDerivedFunctorPlusPageTower_incoming L p q) N
    (fun k hk => F.rightDerivedFunctorPlusPageTower_outgoing K b p q k hk)
    (fun k hk => F.rightDerivedFunctorPlusPageTower_outgoing L b p q k hk)
  have hpage := F.rightDerivedFunctorPlusPageGradedIso_naturality
    f b (a + N) (by omega) p q (by omega) (by omega)
  exact isoTrans_naturality
    ((F.rightDerivedFunctorPlusSpectralSequence K).inversePageInfinityIsoAt a ha (p, q)
      (F.rightDerivedFunctorPlusPageTower_incoming K p q) N
      (fun k hk => F.rightDerivedFunctorPlusPageTower_outgoing K b p q k hk))
    ((F.rightDerivedFunctorPlusSpectralSequence L).inversePageInfinityIsoAt a ha (p, q)
      (F.rightDerivedFunctorPlusPageTower_incoming L p q) N
      (fun k hk => F.rightDerivedFunctorPlusPageTower_outgoing L b p q k hk))
    (F.rightDerivedFunctorPlusPageGradedIso K b (a + N) (by omega) p q (by omega) (by omega))
    (F.rightDerivedFunctorPlusPageGradedIso L b (a + N) (by omega) p q (by omega) (by omega))
    hlimit hpage

end CategoryTheory.Functor

end
