/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltrationSpectralHomotopy
import MathlibExt.Algebra.Homology.FirstQuadrantFirstPageConnecting
import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# A nonzero filtered vertical homotopy over the integers

Only column one is nonzero: it is the integer disk with identity differential from row one
to row zero. An explicit degree-raising identity contracts it from the identity map to zero.
Totalization multiplies this homotopy by minus one. Stage zero has no supported summand,
while stage one contains the whole nonzero disk.

The interval from stage one to the top stage tests the negative lower coordinate of the
actual cone homotopy. Spectral functor composition is exercised on multiplication by two
and three, and homotopy invariance compares the distinct identity and zero maps.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open scoped ZeroObject

namespace FirstQuadrantVerticalDiskHomotopyClients

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev c := ComplexShape.down ℕ
private abbrev D := ChainComplex C ℕ

private abbrev rowObjects (p : ℕ) : C := if p = 1 then Z else 0
private abbrev row : D := (zeroDifferentialFunctor (C := C) c).obj rowObjects
private abbrev zeroRow : D := HomologicalComplex.zero

private abbrev diskObjects : ℕ → D
  | 0 => row
  | 1 => row
  | _ + 2 => zeroRow

private def diskDifferential : (n : ℕ) → diskObjects (n + 1) ⟶ diskObjects n
  | 0 => 𝟙 row
  | _ + 1 => 0

private abbrev F : ChainComplex D ℕ :=
  ChainComplex.of diskObjects diskDifferential (by
    intro n
    cases n <;> exact CategoryTheory.Limits.zero_comp)

private lemma F_d_one_zero : F.d 1 0 = 𝟙 row :=
  ChainComplex.of_d diskObjects diskDifferential (0 : ℕ)

private def diskHom (i j : ℕ) : F.X i ⟶ F.X j :=
  if h : i = 0 ∧ j = 1 then by
    rcases h with ⟨rfl, rfl⟩
    exact 𝟙 row
  else 0

private lemma diskHom_zero_one : diskHom 0 1 = 𝟙 row := by
  rw [diskHom, dite_eq_left (show (0 : ℕ) = 0 ∧ (1 : ℕ) = 1 from ⟨rfl, rfl⟩)]

private lemma diskHom_other (i j : ℕ) (h : ¬ (i = 0 ∧ j = 1)) : diskHom i j = 0 := by
  rw [diskHom, dite_eq_right h]

private def diskContraction : Homotopy (𝟙 F) (0 : F ⟶ F) where
  hom := diskHom
  zero i j hrel := by
    by_cases hij : i = 0 ∧ j = 1
    · rcases hij with ⟨rfl, rfl⟩
      exact False.elim (hrel (show c.Rel 1 0 from rfl))
    · exact diskHom_other i j hij
  comm i := by
    cases i with
    | zero =>
        rw [dNext_eq_zero diskHom 0 (by
            simpa only [ChainComplex.next_nat_zero] using (show ¬ c.Rel 0 0 from by decide)),
          prevD_eq diskHom (show c.Rel 1 0 from rfl), diskHom_zero_one, F_d_one_zero]
        change (𝟙 row) = 0 + (𝟙 row ≫ 𝟙 row) + 0
        simp only [Category.id_comp, zero_add, add_zero]
    | succ i =>
        cases i with
        | zero =>
            rw [dNext_eq diskHom (show c.Rel 1 0 from rfl),
              prevD_eq diskHom (show c.Rel 2 1 from rfl), diskHom_zero_one,
              diskHom_other 1 2 (by decide), F_d_one_zero]
            change (𝟙 row) = (𝟙 row ≫ 𝟙 row) + 0 ≫ F.d 2 1 + 0
            simp only [Category.id_comp, CategoryTheory.Limits.zero_comp, add_zero]
        | succ i =>
            have hz : IsZero (F.X (i + 2)) := by
              change IsZero (HomologicalComplex.zero : D)
              exact HomologicalComplex.isZero_zero
            exact hz.eq_of_src _ _

private abbrev K := HomologicalComplex₂.flip F
private abbrev f : K ⟶ K := 𝟙 K
private abbrev g : K ⟶ K := 0

private def h : Homotopy (flipMap f) (flipMap g) := by
  change Homotopy (𝟙 F) (0 : F ⟶ F)
  exact diskContraction

private lemma h_zero_one_column_one : (h.hom 0 1).f 1 = 𝟙 Z := by
  change (diskHom 0 1).f 1 = 𝟙 Z
  rw [diskHom_zero_one]
  rfl

private lemma column_zero (q : ℕ) : IsZero ((K.X 0).X q) := by
  cases q with
  | zero =>
      change IsZero (0 : C)
      exact isZero_zero C
  | succ q =>
      cases q with
      | zero =>
          change IsZero (0 : C)
          exact isZero_zero C
      | succ q =>
          change IsZero (0 : C)
          exact isZero_zero C

private abbrev Tot := K.total c
private abbrev i10 : Z ⟶ Tot.X 1 := K.ιTotal c 1 0 1 (by decide)
private abbrev i11 : Z ⟶ Tot.X 2 := K.ιTotal c 1 1 2 (by decide)
private abbrev topRecovery : Tot.X 2 ⟶ Z := horizontalTotalTopProjection K 1 1
private abbrev H := verticalTotalHomotopy h

private lemma total_signed : i10 ≫ H.hom 1 2 = -i11 := by
  have ht := ιTotal_verticalTotalHomotopy_hom h 1 0 1 (by decide)
  rw [h_zero_one_column_one, Category.id_comp] at ht
  simpa only [pow_one, Units.smul_def, neg_one_smul] using ht

private lemma i11_recovery : i11 ≫ topRecovery = 𝟙 Z := by
  simpa using ιTotal_horizontalTotalTopProjection K 1 1 1 1 rfl

private lemma total_value : (i10 ≫ H.hom 1 2 ≫ topRecovery).hom (1 : ℤ) = (-1 : ℤ) := by
  have hm : i10 ≫ H.hom 1 2 ≫ topRecovery = -(𝟙 Z) := by
    rw [← Category.assoc, total_signed, Preadditive.neg_comp, i11_recovery]
  have hp := congrArg (fun u : Z ⟶ Z => u.hom (1 : ℤ)) hm
  change (i10 ≫ H.hom 1 2 ≫ topRecovery).hom (1 : ℤ) = (-1 : ℤ) at hp
  exact hp

private abbrev finite := horizontalFilteredTotalComplex K 1
private abbrev finiteH := horizontalFilteredTotalHomotopy h 1
private abbrev pq10 : DownNatHorizontalFilteredFiber 1 1 := ⟨⟨(1, 0), rfl⟩, le_rfl⟩
private abbrev pq11 : DownNatHorizontalFilteredFiber 2 1 := ⟨⟨(1, 1), rfl⟩, le_rfl⟩
private abbrev j10 : Z ⟶ finite.X 1 := horizontalFilteredTotalι K 1 1 pq10
private abbrev j11 : Z ⟶ finite.X 2 := horizontalFilteredTotalι K 1 2 pq11
private abbrev finiteToTotal := horizontalFilteredTotalComplexToTotal K 1

private lemma finite_signed : j10 ≫ finiteH.hom 1 2 = -j11 := by
  have ht := horizontalFilteredTotalHomotopyHom_ι h 1 1 pq10
  rw [h_zero_one_column_one, Category.id_comp] at ht
  simpa only [pow_one, Units.smul_def, neg_one_smul] using ht

private lemma j11_recovery : j11 ≫ finiteToTotal.f 2 ≫ topRecovery = 𝟙 Z := by
  have ht : j11 ≫ finiteToTotal.f 2 = i11 := horizontalFilteredTotalι_toTotal K 1 2 pq11
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun u : Z ⟶ Tot.X 2 => u ≫ topRecovery) ht).trans i11_recovery)

private abbrev complete := horizontalCompleteFilteredTotalComplex K (1 : EInt)
private abbrev eFinite := horizontalCompleteFilteredTotalComplexFiniteIso K 1 (by decide)
private abbrev eFinite₁ := (HomologicalComplex.eval C c 1).mapIso eFinite
private abbrev eFinite₂ := (HomologicalComplex.eval C c 2).mapIso eFinite
private abbrev e := ComplexShape.embeddingDownNat
private abbrev extended := complete.extend e
private abbrev eExtend₁ := complete.extendXIso e (i := 1) (i' := -1) rfl
private abbrev eExtend₂ := complete.extendXIso e (i := 2) (i' := -2) rfl
private abbrev lowerH := horizontalCompleteFiltrationCochainHomotopy h (1 : EInt)
private abbrev lowerI₁ : Z ⟶ extended.X (-1) := j10 ≫ eFinite₁.inv ≫ eExtend₁.inv
private abbrev lowerI₂ : Z ⟶ extended.X (-2) := j11 ≫ eFinite₂.inv ≫ eExtend₂.inv
private abbrev lowerRecovery : extended.X (-2) ⟶ Z :=
  eExtend₂.hom ≫ eFinite₂.hom ≫ finiteToTotal.f 2 ≫ topRecovery

private lemma lower_hom : lowerH.hom (-1) (-2) =
    eExtend₁.hom ≫ eFinite₁.hom ≫ finiteH.hom 1 2 ≫ eFinite₂.inv ≫ eExtend₂.inv := by
  change ((horizontalCompleteFilteredTotalHomotopy h (1 : EInt)).extend e).hom (-1) (-2) = _
  rw [Homotopy.extend_hom_eq _ e (i := 1) (j := 2) rfl rfl,
    horizontalCompleteFilteredTotalHomotopy_hom_coe_of_nonneg h 1 (by decide) 1 2,
    horizontalCompleteFilteredTotalHomotopyOfNonneg_hom h 1 (by decide) 1 2]
  simp only [Category.assoc]

private lemma lower_signed : lowerI₁ ≫ lowerH.hom (-1) (-2) = -lowerI₂ := by
  rw [lower_hom]
  dsimp only [lowerI₁, lowerI₂]
  have ht := congrArg (fun u : Z ⟶ finite.X 2 => u ≫ eFinite₂.inv ≫ eExtend₂.inv) finite_signed
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Preadditive.neg_comp] using ht

private lemma lower_recovery : lowerI₂ ≫ lowerRecovery = 𝟙 Z := by
  dsimp only [lowerI₂, lowerRecovery]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using j11_recovery

private abbrev interval : ComposableArrows EInt 1 :=
  ComposableArrows.mk₁ (homOfLE (show (1 : EInt) ≤ ⊤ from le_top))

private abbrev u := (horizontalCompleteFiltrationCochainDiagram K).map (interval.map' 0 1)
private abbrev Cone := CochainComplex.mappingCone u
private abbrev coneH := horizontalCompleteFiltrationMappingConeHomotopy h interval
private abbrev coneLowerSource : extended.X (-1) ⟶ Cone.X (-2) :=
  (CochainComplex.mappingCone.inl u).v (-1) (-2) (by decide)
private abbrev coneLowerTarget : extended.X (-2) ⟶ Cone.X (-3) :=
  (CochainComplex.mappingCone.inl u).v (-2) (-3) (by decide)
private abbrev coneLowerProjection : Cone.X (-3) ⟶ extended.X (-2) :=
  (CochainComplex.mappingCone.fst u :
    CochainComplex.HomComplex.Cochain Cone extended 1).v (-3) (-2) (by decide)

private lemma cone_lower_signed : lowerI₁ ≫ coneLowerSource ≫ coneH.hom (-2) (-3) =
    lowerI₂ ≫ coneLowerTarget := by
  have hc := horizontalCompleteFiltrationMappingConeHomotopy_inl h interval (-2) (-3)
  change coneLowerSource ≫ coneH.hom (-2) (-3) =
    -lowerH.hom (-1) (-2) ≫ coneLowerTarget at hc
  calc
    _ = lowerI₁ ≫ (-lowerH.hom (-1) (-2) ≫ coneLowerTarget) :=
      congrArg (fun v : extended.X (-1) ⟶ Cone.X (-3) => lowerI₁ ≫ v) hc
    _ = (lowerI₁ ≫ -lowerH.hom (-1) (-2)) ≫ coneLowerTarget :=
      (Category.assoc _ _ _).symm
    _ = -(lowerI₁ ≫ lowerH.hom (-1) (-2)) ≫ coneLowerTarget :=
      congrArg (fun v : Z ⟶ extended.X (-2) => v ≫ coneLowerTarget)
        (Preadditive.comp_neg _ _)
    _ = -(-lowerI₂) ≫ coneLowerTarget :=
      congrArg (fun v : Z ⟶ extended.X (-2) => -v ≫ coneLowerTarget) lower_signed
    _ = _ := by rw [neg_neg]

@[reassoc]
private lemma cone_lower_recovery : coneLowerTarget ≫ coneLowerProjection =
    𝟙 (extended.X (-2)) :=
  CochainComplex.mappingCone.inl_v_fst_v u (-2) (-3) (by decide)

private abbrev coneProbe : Z ⟶ Z :=
  lowerI₁ ≫ coneLowerSource ≫ coneH.hom (-2) (-3) ≫ coneLowerProjection ≫ lowerRecovery

private lemma cone_value : coneProbe.hom (1 : ℤ) = (1 : ℤ) := by
  have hm : coneProbe = 𝟙 Z := by
    dsimp only [coneProbe]
    have ht := congrArg (fun v : Z ⟶ Cone.X (-3) => v ≫ coneLowerProjection ≫ lowerRecovery)
      cone_lower_signed
    have hr : (lowerI₂ ≫ coneLowerTarget) ≫ coneLowerProjection ≫ lowerRecovery = 𝟙 Z := by
      simp only [Category.assoc, cone_lower_recovery_assoc, Category.id_comp]
      exact lower_recovery
    exact (by simpa only [Category.assoc] using ht).trans hr
  exact (congrArg (fun v : Z ⟶ Z => v.hom (1 : ℤ)) hm).trans (ModuleCat.id_apply Z (1 : ℤ))

private abbrev twice : K ⟶ K := (2 : ℤ) • 𝟙 K
private abbrev three : K ⟶ K := (3 : ℤ) • 𝟙 K
private abbrev spectral := horizontalCompleteFiltrationSpectralObjectFunctor (C := C)
private abbrev triangulated :=
  horizontalCompleteFiltrationTriangulatedSpectralObjectFunctor (C := C)

example : (h.hom 0 1).f 1 = 𝟙 Z ∧ f ≠ g := by
  refine ⟨h_zero_one_column_one, ?_⟩
  intro hfg
  have hx := congrArg (fun v : K ⟶ K => ((v.f 1).f 0).hom (1 : ℤ)) hfg
  change (1 : ℤ) = 0 at hx
  exact one_ne_zero hx

example : (i10 ≫ H.hom 1 2 ≫ topRecovery).hom (1 : ℤ) = (-1 : ℤ) ∧ H.hom 1 2 ≠ 0 := by
  refine ⟨total_value, ?_⟩
  intro hz
  have hx := congrArg (fun v : Tot.X 1 ⟶ Tot.X 2 =>
    (i10 ≫ v ≫ topRecovery).hom (1 : ℤ)) hz
  have hbad : (-1 : ℤ) = 0 := total_value.symm.trans
    (hx.trans (by simp only [CategoryTheory.Limits.comp_zero,
      CategoryTheory.Limits.zero_comp, ModuleCat.hom_zero, LinearMap.zero_apply]))
  exact (by decide : (-1 : ℤ) ≠ 0) hbad

example (n m : ℕ) : (horizontalFilteredTotalHomotopy h 0).hom n m = 0 := by
  apply Sigma.hom_ext
  intro pq
  have hp : pq.val.val.1 = 0 := Nat.eq_zero_of_le_zero pq.property
  have hz : IsZero ((K.X pq.val.val.1).X pq.val.val.2) := by
    rw [hp]
    exact column_zero _
  exact hz.eq_of_src _ _

example : j10 ≫ finiteH.hom 1 2 = -j11 := finite_signed

example : finiteH.hom 1 2 ≫ finiteToTotal.f 2 = finiteToTotal.f 1 ≫ H.hom 1 2 :=
  horizontalFilteredTotalHomotopy_toTotal h 1 1 2

example : (j10 ≫ finiteH.hom 1 2 ≫ finiteToTotal.f 2 ≫ topRecovery).hom (1 : ℤ) =
    (-1 : ℤ) := by
  have hm : j10 ≫ finiteH.hom 1 2 ≫ finiteToTotal.f 2 ≫ topRecovery = -(𝟙 Z) := by
    have ht := congrArg (fun v : Z ⟶ finite.X 2 => v ≫ finiteToTotal.f 2 ≫ topRecovery)
      finite_signed
    simpa only [Category.assoc, Preadditive.neg_comp, j11_recovery] using ht
  have hp := congrArg (fun v : Z ⟶ Z => v.hom (1 : ℤ)) hm
  change (j10 ≫ finiteH.hom 1 2 ≫ finiteToTotal.f 2 ≫ topRecovery).hom (1 : ℤ) =
    (-1 : ℤ) at hp
  exact hp

example : coneProbe.hom (1 : ℤ) = (1 : ℤ) := cone_value

example : spectral.map f = spectral.map g :=
  horizontalCompleteFiltrationSpectralObjectMap_eq_of_homotopy h

example : ((twice ≫ three).f 1).f 0 (1 : ℤ) = (6 : ℤ) ∧
    spectral.map (twice ≫ three) = spectral.map twice ≫ spectral.map three := by
  refine ⟨?_, spectral.map_comp twice three⟩
  change (3 : ℤ) • ((2 : ℤ) • (1 : ℤ)) = (6 : ℤ)
  decide

example : triangulated.map (twice ≫ three) =
    triangulated.map twice ≫ triangulated.map three := triangulated.map_comp twice three

end FirstQuadrantVerticalDiskHomotopyClients
