/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import MathlibExt.Algebra.Homology.HomComplex.HomologyRepresentatives
import MathlibExt.Algebra.Homology.HomologicalComplex.ConeBoundary
import MathlibExt.Algebra.Homology.ShortComplex.CycleClassProjection
import MathlibExt.Algebra.Homology.ZeroDifferentialHomology
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Tactic.NormNum

/-!
# Integral cocycles and their shifted homotopy classes

The input is the degree-one cochain from ℤ[0] to ℤ[−1] whose sole component is
the unit map. It is formed by the native single-complex constructor. Its class
is nonzero because the source and target differentials vanish, so no nonzero
cochain is a coboundary. The Hom comparison and both shift comparisons are then
applied to that actual class and to its independently defined target shift.

The native rotated cone sequence for ×2 supplies the signed connecting example.
A sparse cone cycle is constructed from a +2 component and a negative inclusion;
its quotient is the unit and its connecting image is −2. A nonzero split
single-degree diagram also exercises extension outside the natural-index image.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace HomologyRepresentativesIntegerTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev U : CochainComplex C ℤ := (CochainComplex.singleFunctor C 0).obj Z
private abbrev V : CochainComplex C ℤ := (CochainComplex.singleFunctor C 1).obj Z
private abbrev e₀ : U.X 0 ≅ Z := HomologicalComplex.singleObjXSelf (.up ℤ) 0 Z
private abbrev e₁ : V.X 1 ≅ Z := HomologicalComplex.singleObjXSelf (.up ℤ) 1 Z

private lemma dU (i j : ℤ) : U.d i j = 0 := by
  simp [U, CochainComplex.singleFunctor]

private lemma dV (i j : ℤ) : V.d i j = 0 := by
  simp [V, CochainComplex.singleFunctor]

private lemma zero_differential {L : CochainComplex C ℤ}
    (hL : ∀ i j, L.d i j = 0) (n m : ℤ) (h : n + 1 = m) (z : Cochain U L n) :
    δ n m z = 0 := by
  apply Cochain.ext
  intro p q hpq
  rw [δ_v n m h z p q hpq (q - 1) (p + 1) rfl rfl]
  simp only [hL, dU, comp_zero, zero_comp, smul_zero, add_zero, Cochain.zero_v]

private lemma class_injective (L : CochainComplex C ℤ) (q : ℤ)
    (hL : ∀ i j, L.d i j = 0) :
    Function.Injective (cocycleClassMap U L q) := by
  intro z w h
  have hc := congrArg (homologyAddEquiv U L q) h
  rw [homologyAddEquiv_cocycleClassMap, homologyAddEquiv_cocycleClassMap] at hc
  have hb := (CohomologyClass.mk_eq_mk_iff z w).mp hc
  rw [mem_coboundaries_iff (z - w) (q - 1) (by omega)] at hb
  obtain ⟨a, ha⟩ := hb
  have hz : z - w = 0 := by
    apply Cocycle.ext
    exact ha.symm.trans (zero_differential hL (q - 1) q (by omega) a)
  exact sub_eq_zero.mp hz

private abbrev z : Cocycle U V 1 :=
  Cocycle.fromSingleMk e₁.inv (zero_add 1) 2 rfl (by rw [dV, comp_zero])

private lemma cochain_nonzero : z.val ≠ 0 := by
  intro h
  have h0 := Cochain.congr_v h 0 1 rfl
  change (Cochain.fromSingleMk e₁.inv (zero_add 1)).v 0 1 rfl = 0 at h0
  rw [Cochain.fromSingleMk_v] at h0
  have he := congrArg (fun f => e₀.inv ≫ f ≫ e₁.hom) h0
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp, comp_zero, zero_comp] at he
  have hv := ConcreteCategory.congr_hom he (1 : ℤ)
  change (1 : ℤ) = 0 at hv
  norm_num at hv

private abbrev c := cocycleClassMap U V 1 z

private lemma class_nonzero : c ≠ 0 := by
  intro h
  have hz : z = 0 := (class_injective V 1 dV)
    (h.trans (map_zero (cocycleClassMap U V 1).hom).symm)
  exact cochain_nonzero (congrArg Subtype.val hz)

example : z.val ≠ 0 := cochain_nonzero

example : c ≠ 0 := class_nonzero

example : (DerivedCoyoneda.mappedComplexIsoHomSingle Z V).hom.f 1 e₁.inv = z.val :=
  DerivedCoyoneda.mappedComplexIsoHomSingle_hom_apply Z V 1 e₁.inv

example : homologyShiftedHomEquiv U V 1 c = z.shiftedHom :=
  homologyShiftedHomEquiv_cocycleClassMap U V 1 z

example : homologyShiftedHomEquiv U V 1 c ≠ 0 := by
  intro h
  have hc : c = 0 := (homologyShiftedHomEquiv U V 1).injective
    (h.trans (map_zero (homologyShiftedHomEquiv U V 1)).symm)
  exact class_nonzero hc

-- The target-shift input comes from the native cochain operation, before either tested iso.
private abbrev shifted : Cocycle U (V⟦(1 : ℤ)⟧) 0 :=
  z.rightShift 1 0 (zero_add 1)

private lemma shifted_unshift : shifted.rightUnshift 1 rfl = z := by
  apply Cocycle.ext
  change (z.val.rightShift 1 0 (zero_add 1)).rightUnshift 1 rfl = z.val
  exact Cochain.rightUnshift_rightShift (γ := z.val) 1 0 (zero_add 1)

example : (DerivedCoyoneda.homSingleShiftIso Z V 1).hom.f 0
    (Cochain.fromSingleMk e₁.inv (zero_add 1)) =
      Cochain.fromSingleMk (K := V⟦(1 : ℤ)⟧) (p := 0) (q := 0) (n := 0)
        e₁.inv (zero_add 0) :=
  DerivedCoyoneda.homSingleShiftIso_hom_fromSingle Z V 1 0 e₁.inv

example : (DerivedCoyoneda.homSingleShiftHomologyIso Z V 1 0).hom
    (cocycleClassMap U (V⟦(1 : ℤ)⟧) 0 shifted) = c := by
  have h := DerivedCoyoneda.homSingleShiftHomologyIso_cocycleClassMap Z V 1 0 shifted
  have hu : shifted.rightUnshift (0 + 1) rfl = z := shifted_unshift
  have hr : cocycleClassMap U V (0 + 1) (shifted.rightUnshift (0 + 1) rfl) = c :=
    congrArg (fun x : Cocycle U V 1 => cocycleClassMap U V 1 x) hu
  exact h.trans hr

example : (DerivedCoyoneda.homSingleShiftHomologyIso Z V 1 0).hom
    (cocycleClassMap U (V⟦(1 : ℤ)⟧) 0 shifted) ≠ 0 := by
  have hc : (DerivedCoyoneda.homSingleShiftHomologyIso Z V 1 0).hom
      (cocycleClassMap U (V⟦(1 : ℤ)⟧) 0 shifted) = c := by
    have h := DerivedCoyoneda.homSingleShiftHomologyIso_cocycleClassMap Z V 1 0 shifted
    have hu : shifted.rightUnshift (0 + 1) rfl = z := shifted_unshift
    have hr : cocycleClassMap U V (0 + 1) (shifted.rightUnshift (0 + 1) rfl) = c :=
      congrArg (fun x : Cocycle U V 1 => cocycleClassMap U V 1 x) hu
    exact h.trans hr
  exact fun h => class_nonzero (hc.symm.trans h)

private abbrev twice : U ⟶ U := (2 : ℤ) • 𝟙 U
private abbrev B : CochainComplex C ℤ := CochainComplex.mappingCone twice
private abbrev S : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (CochainComplex.mappingCone.inr twice)
    (CochainComplex.mappingCone.triangle twice).mor₃ (by
      apply HomologicalComplex.hom_ext
      intro n
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
        CochainComplex.mappingCone.inr_f_triangle_mor₃_f twice n)

private lemma S_eq_native :
    S = CochainComplex.mappingCone.triangleRotateShortComplex twice := by
  unfold S CochainComplex.mappingCone.triangleRotateShortComplex
  rfl

private abbrev σ (n : ℤ) :=
  CochainComplex.mappingCone.triangleRotateShortComplexSplitting twice n

private lemma hS : S.ShortExact := by
  rw [S_eq_native]
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact (σ n).shortExact

private abbrev A : Cocycle U U 0 := Cocycle.ofHom twice
private abbrev β : Cochain U B (-1) := -CochainComplex.mappingCone.inl twice

private lemma sparse_cycle :
    δ (-1) 0 β +
      A.val.comp (Cochain.ofHom (F := U) (G := B) S.f) (add_zero 0) = 0 := by
  change δ (-1) 0 (-CochainComplex.mappingCone.inl twice) +
    (Cochain.ofHom twice).comp (Cochain.ofHom (CochainComplex.mappingCone.inr twice))
      (add_zero 0) = 0
  rw [δ_neg, CochainComplex.mappingCone.δ_inl, Cochain.ofHom_comp]
  exact neg_add_cancel _

-- The input is formed from the actual differential and cone inclusions.
private abbrev Γ : Cocycle U (CochainComplex.mappingCone S.f) (-1) :=
  CochainComplex.mappingCone.liftCocycle (F := U) (G := B) (K := U)
    S.f A β (by omega) sparse_cycle
private abbrev T := CochainComplex.mappingCone.triangle S.f
private abbrev P := CochainComplex.mappingCone.descShortComplex S
private abbrev W : CochainComplex C ℤ := CochainComplex.mappingCone S.f

private lemma boundary_cocycle :
    (Γ.postcomp T.mor₃).rightUnshift 0 rfl = -A := by
  apply Cocycle.ext
  change ((Γ.postcomp (Cocycle.equivHomShift.symm
      (-CochainComplex.mappingCone.fst (F := U) (G := B) S.f))).rightUnshift 0 rfl).val =
    (-A).val
  calc
    _ = Γ.val.comp (-(CochainComplex.mappingCone.fst (F := U) (G := B) S.f).val) rfl := by
      have h := Cocycle.postcomp_equivHomShift_rightUnshift
        (K := U) (L := W) (M := U) (q := -1) Γ
        (-CochainComplex.mappingCone.fst (F := U) (G := B) S.f)
      have he : ((Γ.postcomp (Cocycle.equivHomShift.symm
          (-CochainComplex.mappingCone.fst (F := U) (G := B) S.f))).rightUnshift 0 rfl).val =
            Γ.val.comp (-(CochainComplex.mappingCone.fst (F := U) (G := B) S.f).val) rfl := h
      exact he
    _ = (-A).val := by
      rw [Cochain.comp_neg]
      exact congrArg Neg.neg
        (CochainComplex.mappingCone.liftCochain_fst (F := U) (G := B) (K := U)
          S.f A.val β (by omega))

private abbrev Γclass := cocycleClassMap U W (-1) Γ
private abbrev negativeClass := cocycleClassMap U U 0 (-A)
private abbrev positiveClass := cocycleClassMap U U 0 A

private lemma shifted_boundary_class :
    (DerivedCoyoneda.homSingleShiftHomologyIso Z U 1 (-1)).hom
      (HomologicalComplex.homologyMap
        (map (𝟙 ((CochainComplex.singleFunctor C 0).obj Z)) T.mor₃) (-1) Γclass) = negativeClass := by
  have hp := cocycleClassMap_postcomp Z (T.mor₃ : W ⟶ U⟦(1 : ℤ)⟧) (-1) Γ
  have hs := DerivedCoyoneda.homSingleShiftHomologyIso_cocycleClassMap
    Z U 1 (-1) (Γ.postcomp T.mor₃)
  have hb : (Γ.postcomp T.mor₃).rightUnshift (-1 + 1) rfl = -A := boundary_cocycle
  have hr : cocycleClassMap U U (-1 + 1)
      ((Γ.postcomp T.mor₃).rightUnshift (-1 + 1) rfl) = negativeClass :=
    congrArg (fun x : Cocycle U U 0 => cocycleClassMap U U 0 x) hb
  have hu : (DerivedCoyoneda.homSingleShiftHomologyIso Z U 1 (-1)).hom
      (cocycleClassMap U (U⟦(1 : ℤ)⟧) (-1) (Γ.postcomp T.mor₃)) =
        negativeClass := hs.trans hr
  exact (congrArg (fun x =>
    (DerivedCoyoneda.homSingleShiftHomologyIso Z U 1 (-1)).hom x) hp).trans hu

private lemma sign_classes_differ : negativeClass ≠ positiveClass := by
  intro h
  have hc : -A = A := (class_injective U 0 dU) h
  have hv := Cochain.congr_v (congrArg Subtype.val hc) 0 0 (add_zero 0)
  change -twice.f 0 = twice.f 0 at hv
  have he := congrArg (fun f => e₀.inv ≫ f ≫ e₀.hom) hv
  simp only [twice, HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f,
    Preadditive.comp_neg, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.assoc, Category.comp_id, Iso.inv_hom_id] at he
  have h1 := ConcreteCategory.congr_hom he (1 : ℤ)
  change (-2 : ℤ) = 2 at h1
  norm_num at h1

example : (DerivedCoyoneda.homSingleShiftHomologyIso Z U 1 (-1)).hom
    (HomologicalComplex.homologyMap
      (map (𝟙 ((CochainComplex.singleFunctor C 0).obj Z)) T.mor₃) (-1) Γclass) = negativeClass :=
  shifted_boundary_class

example : (DerivedCoyoneda.homSingleShiftHomologyIso Z U 1 (-1)).hom
    (HomologicalComplex.homologyMap
      (map (𝟙 ((CochainComplex.singleFunctor C 0).obj Z)) T.mor₃) (-1) Γclass) ≠ positiveClass := by
  rw [shifted_boundary_class]
  exact sign_classes_differ

example : homologyShiftedHomEquiv U U 0 negativeClass =
    (preadditiveCoyoneda.obj (Opposite.op
      ((HomotopyCategory.quotient C (.up ℤ)).obj U))).homologySequenceδ
      ((HomotopyCategory.quotient C (.up ℤ)).mapTriangle.obj T) (-1) 0 rfl
      (homologyShiftedHomEquiv U W (-1) Γclass) := by
  have h := DerivedCoyoneda.homSingleShiftHomology_boundary Z T (-1) Γclass
  have hx : (DerivedCoyoneda.homSingleShiftHomologyIso Z T.obj₁ 1 (-1)).hom
      (HomologicalComplex.homologyMap
        (map (𝟙 ((CochainComplex.singleFunctor C 0).obj Z)) T.mor₃) (-1) Γclass) =
          negativeClass := by
    simpa only [T, CochainComplex.mappingCone.triangle_obj₁] using! shifted_boundary_class
  rw [hx] at h
  simpa only [T, CochainComplex.mappingCone.triangle_obj₁,
    CochainComplex.mappingCone.triangle_obj₃, neg_add_cancel] using! h

private abbrev fCone : Z ⟶ W.X (-1) := e₀.inv ≫ Γ.val.v 0 (-1) rfl

private lemma fCone_cycle : fCone ≫ W.d (-1) 0 = 0 := by
  have h := Cochain.congr_v (Γ.δ_eq_zero 0) 0 0 (add_zero 0)
  rw [δ_v (-1) 0 rfl Γ.val 0 0 (add_zero 0) (-1) 1 rfl rfl,
    dU, zero_comp, smul_zero, add_zero, Cochain.zero_v] at h
  exact (Category.assoc _ _ _).trans ((congrArg (fun f => e₀.inv ≫ f) h).trans comp_zero)

private lemma cycle_sc {D : Type*} [Category* D] [Abelian D]
    (K : CochainComplex D ℤ) (q : ℤ) {X : D} (f : X ⟶ K.X q)
    (hf : f ≫ K.d q (q + 1) = 0) : f ≫ (K.sc q).g = 0 := by
  have hn : (ComplexShape.up ℤ).next q = q + 1 :=
    ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
  change f ≫ K.d q ((ComplexShape.up ℤ).next q) = 0
  rw [hn]
  exact hf

private abbrev fD : Z ⟶ (U⟦(1 : ℤ)⟧).X (-1) := e₀.inv
private abbrev fB : Z ⟶ B.X (-1) :=
  e₀.inv ≫ (-((CochainComplex.mappingCone.inl twice).v 0 (-1) rfl))
private abbrev fA : Z ⟶ U.X 0 := (-2 : ℤ) • e₀.inv

private lemma fD_cycle : fD ≫ (U⟦(1 : ℤ)⟧).d (-1) 0 = 0 := by
  rw [CochainComplex.shiftFunctor_obj_d', dU, smul_zero, comp_zero]

private lemma fB_projection : fB ≫ S.g.f (-1) = fD := by
  change (e₀.inv ≫ (-((CochainComplex.mappingCone.inl twice).v 0 (-1) rfl))) ≫
    (CochainComplex.mappingCone.triangle twice).mor₃.f (-1) = e₀.inv
  rw [Category.assoc, Preadditive.neg_comp,
    CochainComplex.mappingCone.inl_v_triangle_mor₃_f twice 0 (-1) rfl, neg_neg]
  simp [CochainComplex.shiftFunctorObjXIso]

private lemma fA_boundary : fA ≫ S.f.f 0 = fB ≫ B.d (-1) 0 := by
  change ((-2 : ℤ) • e₀.inv) ≫ (CochainComplex.mappingCone.inr twice).f 0 =
    (e₀.inv ≫ (-((CochainComplex.mappingCone.inl twice).v 0 (-1) rfl))) ≫ B.d (-1) 0
  rw [Category.assoc, Preadditive.neg_comp,
    CochainComplex.mappingCone.inl_v_d twice 0 (-1) 1 rfl rfl,
    dU, zero_comp, sub_zero]
  simp only [twice, HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f,
    Preadditive.comp_neg, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.assoc, Category.id_comp]
  simp

private lemma cone_projection : fCone ≫ P.f (-1) = fD := by
  let p : W.X (-1) ⟶ (U⟦(1 : ℤ)⟧).X (-1) := P.f (-1)
  let r : B.X (-1) ⟶ (U⟦(1 : ℤ)⟧).X (-1) := S.g.f (-1)
  let s : W.X (-1) ⟶ B.X (-1) :=
    (CochainComplex.mappingCone.snd (F := U) (G := B) S.f).v (-1) (-1) (add_zero (-1))
  have hp : p = s ≫ r := by
    simpa only [p, s, r, P, CochainComplex.mappingCone.descShortComplex,
      Cochain.zero_v, comp_zero, zero_add] using
      CochainComplex.mappingCone.desc_f (F := U) (G := B) (K := U⟦(1 : ℤ)⟧) S.f 0 S.g
        (by rw [δ_zero, S.zero, Cochain.ofHom_zero]) (-1) 0 rfl
  have hs : Γ.val.v 0 (-1) rfl ≫ s = β.v 0 (-1) rfl :=
    CochainComplex.mappingCone.liftCochain_v_snd_v
      (F := U) (G := B) (K := U) S.f A.val β (by omega) 0 (-1) rfl
  change fCone ≫ p = fD
  calc
    _ = e₀.inv ≫ ((Γ.val.v 0 (-1) rfl ≫ s) ≫ r) := by
      rw [hp]
      simp only [fCone, Category.assoc]
    _ = e₀.inv ≫ β.v 0 (-1) rfl ≫ r :=
      congrArg (fun f : U.X 0 ⟶ B.X (-1) => e₀.inv ≫ f ≫ r) hs
    _ = fD := by
      simpa only [fB, β, r, Cochain.neg_v, Category.assoc] using fB_projection

private abbrev coneClassMap : Z ⟶ W.homology (-1) :=
  (W.sc (-1)).liftCycles fCone (cycle_sc W (-1) fCone fCone_cycle) ≫ W.homologyπ (-1)
private abbrev unitClassMap : Z ⟶ (U⟦(1 : ℤ)⟧).homology (-1) :=
  ((U⟦(1 : ℤ)⟧).sc (-1)).liftCycles fD (cycle_sc _ (-1) fD fD_cycle) ≫
    (U⟦(1 : ℤ)⟧).homologyπ (-1)
private abbrev boundaryClassMap : Z ⟶ U.homology 0 :=
  (U.sc 0).liftCycles fA (cycle_sc U 0 fA (by rw [dU, comp_zero])) ≫ U.homologyπ 0
private abbrev decode : U.homology 0 ⟶ Z :=
  (HomologicalComplex.zeroDifferentialHomologyIso U 0 dU).hom ≫ e₀.hom

private lemma projected_unit :
    coneClassMap ≫ HomologicalComplex.homologyMap P (-1) = unitClassMap := by
  let π : W.X (-1) ⟶ ((U⟦(1 : ℤ)⟧).sc (-1)).X₂ := P.f (-1)
  let k : Z ⟶ ((U⟦(1 : ℤ)⟧).sc (-1)).X₂ := fCone ≫ π
  have hk : k = fD := cone_projection
  have hw : k ≫ ((U⟦(1 : ℤ)⟧).sc (-1)).g = 0 :=
    (congrArg (fun a => a ≫ ((U⟦(1 : ℤ)⟧).sc (-1)).g) hk).trans
      (cycle_sc _ (-1) fD fD_cycle)
  have h := ShortComplex.liftCycles_homologyMap
    ((HomologicalComplex.shortComplexFunctor C (.up ℤ) (-1)).map P) fCone
    (cycle_sc W (-1) fCone fCone_cycle)
  change coneClassMap ≫ HomologicalComplex.homologyMap P (-1) =
    ((U⟦(1 : ℤ)⟧).sc (-1)).liftCycles (fCone ≫ P.f (-1)) _ ≫
      (U⟦(1 : ℤ)⟧).homologyπ (-1) at h
  have hl : ((U⟦(1 : ℤ)⟧).sc (-1)).liftCycles k hw =
        ((U⟦(1 : ℤ)⟧).sc (-1)).liftCycles fD (cycle_sc _ (-1) fD fD_cycle) := by
    apply (cancel_mono ((U⟦(1 : ℤ)⟧).sc (-1)).iCycles).mp
    simpa only [ShortComplex.liftCycles_i] using hk
  exact h.trans (congrArg (fun a => a ≫ (U⟦(1 : ℤ)⟧).homologyπ (-1)) hl)

private lemma rel_neg_one_zero : (ComplexShape.up ℤ).Rel (-1) 0 :=
  ComplexShape.up_mk _ _ rfl

private lemma actual_connecting :
    unitClassMap ≫ hS.δ (-1) 0 rel_neg_one_zero = boundaryClassMap := by
  have h := hS.δ_eq (-1) 0 rel_neg_one_zero fD fD_cycle fB fB_projection fA fA_boundary
    1 (ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl))
  simpa only [unitClassMap, boundaryClassMap, HomologicalComplex.liftCycles,
    Category.assoc] using! h

private lemma decoded_boundary : boundaryClassMap ≫ decode = (-2 : ℤ) • 𝟙 Z := by
  have hl : (U.sc 0).liftCycles fA (cycle_sc U 0 fA (by rw [dU, comp_zero])) =
      fA ≫ (U.sc 0).liftCycles (𝟙 _) (by rw [Category.id_comp]; exact dU _ _) := by
    apply (cancel_mono (U.sc 0).iCycles).mp
    rw [Category.assoc, ShortComplex.liftCycles_i, ShortComplex.liftCycles_i]
    simpa only [HomologicalComplex.sc] using! (Category.comp_id fA).symm
  change ((U.sc 0).liftCycles fA _ ≫ U.homologyπ 0) ≫
    (HomologicalComplex.zeroDifferentialHomologyIso U 0 dU).hom ≫ e₀.hom = _
  rw [hl]
  change fA ≫ HomologicalComplex.zeroDifferentialClassMap U 0 dU ≫
    (HomologicalComplex.zeroDifferentialHomologyIso U 0 dU).hom ≫ e₀.hom = _
  rw [HomologicalComplex.zeroDifferentialClassMap_homologyIso_assoc]
  simp only [fA, Preadditive.zsmul_comp, Iso.inv_hom_id]

private lemma decoded_cone_boundary :
    coneClassMap ≫ HomologicalComplex.homologyMap P (-1) ≫
      hS.δ (-1) 0 rel_neg_one_zero ≫ decode = (-2 : ℤ) • 𝟙 Z := by
  calc
    _ = unitClassMap ≫ hS.δ (-1) 0 rel_neg_one_zero ≫ decode := by
      simpa only [Category.assoc] using!
        congrArg (fun f => f ≫ hS.δ (-1) 0 rel_neg_one_zero ≫ decode) projected_unit
    _ = boundaryClassMap ≫ decode := by
      simpa only [Category.assoc] using! congrArg (fun f => f ≫ decode) actual_connecting
    _ = (-2 : ℤ) • 𝟙 Z := decoded_boundary

private lemma decoded_native_boundary :
    coneClassMap ≫ HomologicalComplex.homologyMap T.mor₃ (-1) ≫
      (CochainComplex.ShiftSequence.shiftIso C 1 (-1) 0 (by omega)).hom.app U ≫ decode =
        (-2 : ℤ) • 𝟙 Z := by
  have h := congrArg (fun f => coneClassMap ≫ f ≫ decode)
    (CochainComplex.mappingCone.homologyMap_triangle_mor₃_comp_shiftIso hS (-1))
  have hn : coneClassMap ≫ HomologicalComplex.homologyMap T.mor₃ (-1) ≫
      (CochainComplex.ShiftSequence.shiftIso C 1 (-1) 0 (by omega)).hom.app U ≫ decode =
        coneClassMap ≫ HomologicalComplex.homologyMap P (-1) ≫
          hS.δ (-1) 0 rel_neg_one_zero ≫ decode := by
    simpa only [T, P, S, CochainComplex.mappingCone.triangleRotateShortComplex_X₁,
      neg_add_cancel, Category.assoc] using! h
  exact hn.trans decoded_cone_boundary

example : (coneClassMap ≫ HomologicalComplex.homologyMap P (-1) ≫
    hS.δ (-1) 0 rel_neg_one_zero ≫ decode).hom (1 : ℤ) = -2 := by
  exact (ConcreteCategory.congr_hom decoded_cone_boundary (1 : ℤ)).trans
    (by change (-2 : ℤ) • (1 : ℤ) = -2; norm_num)

example : (coneClassMap ≫ HomologicalComplex.homologyMap T.mor₃ (-1) ≫
    (CochainComplex.ShiftSequence.shiftIso C 1 (-1) 0 (by omega)).hom.app U ≫ decode).hom
      (1 : ℤ) = -2 := by
  exact (ConcreteCategory.congr_hom decoded_native_boundary (1 : ℤ)).trans
    (by change (-2 : ℤ) • (1 : ℤ) = -2; norm_num)

example : (coneClassMap ≫ HomologicalComplex.homologyMap T.mor₃ (-1) ≫
    (CochainComplex.ShiftSequence.shiftIso C 1 (-1) 0 (by omega)).hom.app U ≫ decode).hom
      (1 : ℤ) ≠ (2 : ℤ) := by
  intro h
  have hz : (coneClassMap ≫ HomologicalComplex.homologyMap T.mor₃ (-1) ≫
      (CochainComplex.ShiftSequence.shiftIso C 1 (-1) 0 (by omega)).hom.app U ≫ decode).hom
        (1 : ℤ) = -2 :=
    (ConcreteCategory.congr_hom decoded_native_boundary (1 : ℤ)).trans
      (by change (-2 : ℤ) • (1 : ℤ) = -2; norm_num)
  have hn : (-2 : ℤ) = 2 := hz.symm.trans h
  norm_num at hn

private abbrev F : C ⥤ AddCommGrpCat := forget₂ C AddCommGrpCat

example : (S.map (F.mapHomologicalComplex (.up ℤ))).ShortExact :=
  CochainComplex.mappingCone.degreewiseSplit_map_shortExact F S σ

example : HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (.up ℤ)).map T.mor₃ ≫
      ((F.mapHomologicalComplex (.up ℤ)).commShiftIso 1).hom.app U) (-1) ≫
      (CochainComplex.ShiftSequence.shiftIso AddCommGrpCat 1 (-1) 0 (by omega)).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj U) =
    HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (.up ℤ)).map P) (-1) ≫
        (CochainComplex.mappingCone.degreewiseSplit_map_shortExact F S σ).δ (-1) 0 rfl :=
  CochainComplex.mappingCone.homologyMap_map_triangle_mor₃_comp_shiftIso F S σ (-1)

-- A second input class is formed directly in the mapped Coyoneda complex.
private abbrev FZ := preadditiveCoyoneda.obj (Opposite.op Z)
private abbrev FCone := (FZ.mapHomologicalComplex (.up ℤ)).obj W
private abbrev HCone := CochainComplex.HomComplex U W
private abbrev θ := DerivedCoyoneda.mappedComplexIsoHomSingle Z W
private abbrev cochainForget : AddCommGrpCat.of (Cocycle U W (-1)) ⟶ HCone.X (-1) :=
  AddCommGrpCat.ofHom (Cocycle.toCochainAddMonoidHom U W (-1))
private abbrev gammaMultiple : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (Cocycle U W (-1)) :=
  AddCommGrpCat.ofHom {
    toFun := fun n => n • Γ
    map_zero' := by simp
    map_add' := fun a b => add_zsmul Γ a b }
private abbrev fMultiple : AddCommGrpCat.of ℤ ⟶ FCone.X (-1) :=
  AddCommGrpCat.ofHom {
    toFun := fun n => n • fCone
    map_zero' := by simp; rfl
    map_add' := fun a b => add_zsmul fCone a b }

private lemma fMultiple_cycle : fMultiple ≫ FCone.d (-1) 0 = 0 := by
  apply AddCommGrpCat.ext
  intro n
  change (n • fCone) ≫ W.d (-1) 0 = 0
  rw [Preadditive.zsmul_comp, fCone_cycle, smul_zero]

private abbrev mappedClassMap : AddCommGrpCat.of ℤ ⟶ FCone.homology (-1) :=
  (FCone.sc (-1)).liftCycles fMultiple (cycle_sc FCone (-1) fMultiple fMultiple_cycle) ≫
    FCone.homologyπ (-1)
private abbrev mappedInput : ↥(FCone.homology (-1)) := mappedClassMap (1 : ℤ)

private lemma forward_cochains : fMultiple ≫ θ.hom.f (-1) = gammaMultiple ≫ cochainForget := by
  apply AddCommGrpCat.ext
  intro n
  change θ.hom.f (-1) (n • fCone) = (n • Γ).val
  have h := DerivedCoyoneda.mappedComplexIsoHomSingle_hom_apply Z W (-1) (n • fCone)
  refine h.trans ?_
  change (Cochain.fromSingleEquiv (zero_add (-1))).symm (n • fCone) = n • Γ.val
  rw [map_zsmul]
  congr 1
  have hs := (Cochain.fromSingleEquiv (X := Z) (K := W)
    (p := 0) (q := -1) (n := -1) (zero_add (-1))).symm_apply_apply Γ.val
  simpa only [U, W, fCone, e₀, Cochain.fromSingleEquiv_apply] using hs

private lemma forward_class : HomologicalComplex.homologyMap θ.hom (-1) mappedInput = Γclass := by
  let R := HCone.sc (-1)
  have hf : cochainForget ≫ R.g = 0 := by
    ext c
    exact c.δ_eq_zero _
  have h := ShortComplex.liftCycles_homologyMap
    ((HomologicalComplex.shortComplexFunctor AddCommGrpCat (.up ℤ) (-1)).map θ.hom)
    fMultiple (cycle_sc FCone (-1) fMultiple fMultiple_cycle)
  change mappedClassMap ≫ HomologicalComplex.homologyMap θ.hom (-1) =
    R.liftCycles (fMultiple ≫ θ.hom.f (-1)) _ ≫ HCone.homologyπ (-1) at h
  have hl : R.liftCycles (fMultiple ≫ θ.hom.f (-1))
      (by rw [forward_cochains, Category.assoc, hf, comp_zero]) =
        gammaMultiple ≫ R.liftCycles cochainForget hf := by
    apply (cancel_mono R.iCycles).mp
    simpa only [ShortComplex.liftCycles_i, Category.assoc] using! forward_cochains
  have hclass : mappedClassMap ≫ HomologicalComplex.homologyMap θ.hom (-1) =
      gammaMultiple ≫ cocycleClassMap U W (-1) := by
    rw [cocycleClassMap_eq]
    simpa only [R, cochainForget, Category.assoc] using!
      h.trans (congrArg (fun f => f ≫ HCone.homologyπ (-1)) hl)
  have hx := ConcreteCategory.congr_hom hclass (1 : ℤ)
  calc
    _ = (mappedClassMap ≫ HomologicalComplex.homologyMap θ.hom (-1)) (1 : ℤ) :=
      (ConcreteCategory.comp_apply mappedClassMap
        (HomologicalComplex.homologyMap θ.hom (-1)) (1 : ℤ)).symm
    _ = (gammaMultiple ≫ cocycleClassMap U W (-1)) (1 : ℤ) := hx
    _ = cocycleClassMap U W (-1) (gammaMultiple (1 : ℤ)) :=
      ConcreteCategory.comp_apply gammaMultiple (cocycleClassMap U W (-1)) (1 : ℤ)
    _ = Γclass := by
      change cocycleClassMap U W (-1) ((1 : ℤ) • Γ) = _
      rw [one_zsmul]

example : homologyShiftedHomEquiv U U 0
    (HomologicalComplex.homologyMap (DerivedCoyoneda.mappedComplexIsoHomSingle Z U).hom 0
      (((CochainComplex.ShiftSequence.shiftIso AddCommGrpCat 1 (-1) 0 (by omega)).hom.app
        ((FZ.mapHomologicalComplex (.up ℤ)).obj U))
        (HomologicalComplex.homologyMap
          (((FZ.mapHomologicalComplex (.up ℤ)).commShiftIso 1).hom.app U) (-1)
          (HomologicalComplex.homologyMap
            ((FZ.mapHomologicalComplex (.up ℤ)).map T.mor₃) (-1) mappedInput)))) =
      homologyShiftedHomEquiv U U 0 negativeClass := by
  have h := DerivedCoyoneda.mappedCoyoneda_triangle_representative Z T (-1) mappedInput
  have hx : HomologicalComplex.homologyMap
      (DerivedCoyoneda.mappedComplexIsoHomSingle Z T.obj₃).hom (-1) mappedInput = Γclass := by
    simpa only [T, CochainComplex.mappingCone.triangle_obj₃, θ] using! forward_class
  rw [hx] at h
  have hb := DerivedCoyoneda.homSingleShiftHomology_boundary Z T (-1) Γclass
  have hc : (DerivedCoyoneda.homSingleShiftHomologyIso Z T.obj₁ 1 (-1)).hom
      (HomologicalComplex.homologyMap
        (map (𝟙 ((CochainComplex.singleFunctor C 0).obj Z)) T.mor₃) (-1) Γclass) =
          negativeClass := by
    simpa only [T, CochainComplex.mappingCone.triangle_obj₁] using! shifted_boundary_class
  rw [hc] at hb
  simpa only [T, CochainComplex.mappingCone.triangle_obj₁,
    CochainComplex.mappingCone.triangle_obj₃, FZ, neg_add_cancel] using! h.trans hb.symm

private abbrev NatU : CochainComplex C ℕ := (CochainComplex.single₀ C).obj Z
private abbrev NatS : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (biprod.inl : NatU ⟶ NatU ⊞ NatU)
    (biprod.snd : NatU ⊞ NatU ⟶ NatU) (by simp)
private def NatSplit : NatS.Splitting where
  r := biprod.fst
  s := biprod.inr
  id := biprod.total
private abbrev NatSplits (n : ℕ) := NatSplit.map (HomologicalComplex.eval C (.up ℕ) n)
private abbrev e := ComplexShape.embeddingUpNat
private abbrev extended := NatS.map (e.extendFunctor C)
private abbrev offImage := HomologicalComplex.extendDiagramSplitting NatS NatSplits e (-1)

private lemma outside (n : ℕ) : e.f n ≠ (-1 : ℤ) := by
  change (n : ℤ) ≠ -1
  omega

example : ¬ IsZero (NatU.X 0) := by
  intro h
  have hz : IsZero Z := h.of_iso
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 Z).symm
  have he := ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 Z) 0) (1 : ℤ)
  change (1 : ℤ) = 0 at he
  norm_num at he

example : IsZero (extended.X₁.X (-1)) ∧ IsZero (extended.X₂.X (-1)) ∧
    IsZero (extended.X₃.X (-1)) := by
  exact ⟨NatS.X₁.isZero_extend_X e (-1) outside,
    NatS.X₂.isZero_extend_X e (-1) outside, NatS.X₃.isZero_extend_X e (-1) outside⟩

example : offImage.r = 0 ∧ offImage.s = 0 := by
  exact ⟨(NatS.X₂.isZero_extend_X e (-1) outside).eq_of_src _ _,
    (NatS.X₃.isZero_extend_X e (-1) outside).eq_of_src _ _⟩


-- The same nonzero split diagram is now evaluated at e(0), independently of its splitting maps.
private abbrev imageDiagram : ShortComplex C :=
  extended.map (HomologicalComplex.eval C (.up ℤ) (e.f 0))
private abbrev imageSplit : imageDiagram.Splitting :=
  HomologicalComplex.extendDiagramSplitting NatS NatSplits e (e.f 0)
private abbrev imageLeft : imageDiagram.X₁ ≅ NatU.X 0 := NatU.extendXIso e rfl
private abbrev imageMiddle : imageDiagram.X₂ ≅ (NatU ⊞ NatU).X 0 :=
  (NatU ⊞ NatU).extendXIso e rfl
private abbrev imageCompare : imageDiagram ≅ NatS.map (HomologicalComplex.eval C (.up ℕ) 0) :=
  NatS.mapNatIso (e.extendFunctorCompEvalIso C (rfl : e.f 0 = e.f 0))
private abbrev natCoordinate : NatU.X 0 ≅ Z :=
  HomologicalComplex.singleObjXSelf (.up ℕ) 0 Z
private abbrev natUnit : Z ⟶ NatU.X 0 := natCoordinate.inv
private abbrev rawImageLeft : Z ⟶ imageDiagram.X₂ :=
  natUnit ≫ (biprod.inl : NatU ⟶ NatU ⊞ NatU).f 0 ≫ imageMiddle.inv
private abbrev rawImageSection : Z ⟶ imageDiagram.X₃ := natUnit ≫ imageLeft.inv

private lemma imageSplit_formula : imageSplit = (NatSplits 0).ofIso imageCompare.symm := by
  classical
  let h : ∃ n : ℕ, e.f n = e.f 0 := ⟨0, rfl⟩
  have hindex : ∀ (n : ℕ) (hn : e.f n = e.f 0),
      (NatSplits n).ofIso (NatS.mapNatIso (e.extendFunctorCompEvalIso C hn)).symm =
        (NatSplits 0).ofIso imageCompare.symm := by
    intro n hn
    have hn0 : n = 0 := e.injective_f hn
    subst n
    rfl
  dsimp only [imageSplit]
  unfold HomologicalComplex.extendDiagramSplitting
  simp only [dif_pos h]
  exact hindex (Classical.choose h) (Classical.choose_spec h)

private lemma image_r : imageSplit.r ≫ imageLeft.hom =
    imageMiddle.hom ≫ (biprod.fst : NatU ⊞ NatU ⟶ NatU).f 0 := by
  have hr : imageSplit.r = imageMiddle.hom ≫
      (biprod.fst : NatU ⊞ NatU ⟶ NatU).f 0 ≫ imageLeft.inv := by
    rw [imageSplit_formula]
    rfl
  let t := imageMiddle.hom ≫ (biprod.fst : NatU ⊞ NatU ⟶ NatU).f 0
  have hc : (imageMiddle.hom ≫ (biprod.fst : NatU ⊞ NatU ⟶ NatU).f 0 ≫
      imageLeft.inv) ≫ imageLeft.hom = t :=
    (congrArg (fun m => m ≫ imageLeft.hom)
      (Category.assoc imageMiddle.hom _ imageLeft.inv).symm).trans
        ((Category.assoc t imageLeft.inv imageLeft.hom).trans
          ((congrArg (fun m => t ≫ m) imageLeft.inv_hom_id).trans (Category.comp_id t)))
  exact (congrArg (fun m => m ≫ imageLeft.hom) hr).trans hc

private lemma image_s : imageSplit.s ≫ imageMiddle.hom =
    imageLeft.hom ≫ (biprod.inr : NatU ⟶ NatU ⊞ NatU).f 0 := by
  have hs : imageSplit.s = imageLeft.hom ≫
      (biprod.inr : NatU ⟶ NatU ⊞ NatU).f 0 ≫ imageMiddle.inv := by
    rw [imageSplit_formula]
    rfl
  let t := imageLeft.hom ≫ (biprod.inr : NatU ⟶ NatU ⊞ NatU).f 0
  have hc : (imageLeft.hom ≫ (biprod.inr : NatU ⟶ NatU ⊞ NatU).f 0 ≫
      imageMiddle.inv) ≫ imageMiddle.hom = t :=
    (congrArg (fun m => m ≫ imageMiddle.hom)
      (Category.assoc imageLeft.hom _ imageMiddle.inv).symm).trans
        ((Category.assoc t imageMiddle.inv imageMiddle.hom).trans
          ((congrArg (fun m => t ≫ m) imageMiddle.inv_hom_id).trans (Category.comp_id t)))
  exact (congrArg (fun m => m ≫ imageMiddle.hom) hs).trans hc

example : imageSplit.r ≫ imageLeft.hom =
    imageMiddle.hom ≫ (biprod.fst : NatU ⊞ NatU ⟶ NatU).f 0 := image_r

example : imageSplit.s ≫ imageMiddle.hom =
    imageLeft.hom ≫ (biprod.inr : NatU ⟶ NatU ⊞ NatU).f 0 := image_s

private lemma rawImageLeft_value :
    (rawImageLeft ≫ imageSplit.r ≫ imageLeft.hom ≫ natCoordinate.hom).hom (1 : ℤ) =
      (1 : ℤ) := by
  have hr := congrArg (fun m => rawImageLeft ≫ m) image_r
  have hb : (biprod.inl : NatU ⟶ NatU ⊞ NatU).f 0 ≫
      (biprod.fst : NatU ⊞ NatU ⟶ NatU).f 0 = 𝟙 (NatU.X 0) :=
    by simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      HomologicalComplex.congr_hom (biprod.inl_fst (X := NatU) (Y := NatU)) 0
  have h : rawImageLeft ≫ imageSplit.r ≫ imageLeft.hom = natUnit := by
    simpa only [rawImageLeft, Category.assoc, Iso.inv_hom_id_assoc, hb,
      Category.comp_id] using hr
  have hunit : (rawImageLeft ≫ imageSplit.r ≫ imageLeft.hom) ≫
      natCoordinate.hom = 𝟙 Z :=
    (congrArg (fun m => m ≫ natCoordinate.hom) h).trans natCoordinate.inv_hom_id
  simpa only [Category.assoc, ConcreteCategory.id_apply] using
    ConcreteCategory.congr_hom hunit (1 : ℤ)

private lemma rawImageSection_value :
    (rawImageSection ≫ imageSplit.s ≫ imageMiddle.hom ≫
      (biprod.snd : NatU ⊞ NatU ⟶ NatU).f 0 ≫ natCoordinate.hom).hom (1 : ℤ) =
        (1 : ℤ) := by
  have hs := congrArg (fun m => rawImageSection ≫ m ≫
      (biprod.snd : NatU ⊞ NatU ⟶ NatU).f 0) image_s
  have hb : (biprod.inr : NatU ⟶ NatU ⊞ NatU).f 0 ≫
      (biprod.snd : NatU ⊞ NatU ⟶ NatU).f 0 = 𝟙 (NatU.X 0) :=
    by simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      HomologicalComplex.congr_hom (biprod.inr_snd (X := NatU) (Y := NatU)) 0
  have hleft : rawImageSection ≫ imageSplit.s ≫ imageMiddle.hom ≫
      (biprod.snd : NatU ⊞ NatU ⟶ NatU).f 0 =
        natUnit ≫ imageLeft.inv ≫ imageLeft.hom := by
    simpa only [rawImageSection, Category.assoc, hb, Category.comp_id] using hs
  have hcancel : natUnit ≫ imageLeft.inv ≫ imageLeft.hom = natUnit :=
    (congrArg (fun m => natUnit ≫ m) imageLeft.inv_hom_id).trans
      (Category.comp_id natUnit)
  have h : rawImageSection ≫ imageSplit.s ≫ imageMiddle.hom ≫
      (biprod.snd : NatU ⊞ NatU ⟶ NatU).f 0 = natUnit := hleft.trans hcancel
  have hunit : (rawImageSection ≫ imageSplit.s ≫ imageMiddle.hom ≫
      (biprod.snd : NatU ⊞ NatU ⟶ NatU).f 0) ≫ natCoordinate.hom = 𝟙 Z :=
    (congrArg (fun m => m ≫ natCoordinate.hom) h).trans natCoordinate.inv_hom_id
  simpa only [Category.assoc, ConcreteCategory.id_apply] using
    ConcreteCategory.congr_hom hunit (1 : ℤ)

example : (rawImageLeft ≫ imageSplit.r ≫ imageLeft.hom ≫ natCoordinate.hom).hom
      (1 : ℤ) = (1 : ℤ) ∧
    (rawImageLeft ≫ imageSplit.r ≫ imageLeft.hom ≫ natCoordinate.hom).hom (1 : ℤ) ≠ 0 := by
  exact ⟨rawImageLeft_value, by rw [rawImageLeft_value]; norm_num⟩

example : (rawImageSection ≫ imageSplit.s ≫ imageMiddle.hom ≫
    (biprod.snd : NatU ⊞ NatU ⟶ NatU).f 0 ≫ natCoordinate.hom).hom
      (1 : ℤ) = (1 : ℤ) ∧
    (rawImageSection ≫ imageSplit.s ≫ imageMiddle.hom ≫
      (biprod.snd : NatU ⊞ NatU ⟶ NatU).f 0 ≫ natCoordinate.hom).hom (1 : ℤ) ≠ 0 := by
  exact ⟨rawImageSection_value, by rw [rawImageSection_value]; norm_num⟩

end HomologyRepresentativesIntegerTests
