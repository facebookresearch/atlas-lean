/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologyExtensionFunctorIso
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# A nonzero connecting map in an extension diagram

The positive-projection short exact sequence of the native multiplication3 cone
on the constant ℤ/9 complex has connecting class1→3. Two parallel sequence maps,
multiplication2 and multiplication3, give connecting coordinates6 and0. The exact
carrier lift and the natural extension comparison are tested on this actual diagram.
Precomposition from an independent Type1 index uses the same comparison components.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex CochainComplex.HomComplex
open CategoryTheory.ShortComplex.ShortExact

namespace HomologyExtensionDiagramTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev N : C := ModuleCat.of ℤ (ZMod 9)
private abbrev c := ComplexShape.up ℤ

private abbrev K : CochainComplex C ℤ :=
  CochainComplex.of (fun _ : ℤ => N) (fun _ => 0) (by intro n; simp)

private theorem K_d (i j : ℤ) : K.d i j = 0 := by
  by_cases h : i + 1 = j
  · subst j
    exact CochainComplex.of_d (fun _ : ℤ => N) (fun _ : ℤ => (0 : N ⟶ N)) i
  · exact CochainComplex.of_d_ne (fun _ : ℤ => N) (fun _ : ℤ => (0 : N ⟶ N)) h

private def q : N ⟶ N := (3 : ℤ) • 𝟙 N

private theorem q_apply (x : ZMod 9) : q.hom x = 3 * x := by
  simp only [q, ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id,
    LinearMap.id_apply, zsmul_eq_mul]
  norm_num

private def f : K ⟶ K := CochainComplex.ofHom (fun _ => q) (by intro n; simp [K_d])

private abbrev M := mappingCone f
private abbrev P := K⟦(1 : ℤ)⟧
private abbrev shiftX (n : ℤ) := K.shiftFunctorObjXIso 1 n (n + 1) (by omega)

private def coneProjection : M ⟶ P := -(mappingCone.triangle f).mor₃

@[reassoc]
private theorem coneProjection_inl (n : ℤ) :
    (mappingCone.inl f).v (n + 1) n (by omega) ≫ coneProjection.f n = (shiftX n).inv := by
  change (mappingCone.inl f).v (n + 1) n (by omega) ≫
    (-(mappingCone.triangle f).mor₃).f n = (shiftX n).inv
  rw [HomologicalComplex.neg_f_apply, comp_neg,
    mappingCone.inl_v_triangle_mor₃_f, neg_neg]
  rfl

@[reassoc]
private theorem coneProjection_inr (n : ℤ) :
    (mappingCone.inr f).f n ≫ coneProjection.f n = 0 := by
  change (mappingCone.inr f).f n ≫ (-(mappingCone.triangle f).mor₃).f n = 0
  rw [HomologicalComplex.neg_f_apply, comp_neg,
    mappingCone.inr_f_triangle_mor₃_f, neg_zero]

private abbrev S : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (mappingCone.inr f) coneProjection (by
    unfold coneProjection
    rw [comp_neg, mappingCone.inr_triangleδ, neg_zero])

private def splitDegree (n : ℤ) : (S.map (HomologicalComplex.eval C c n)).Splitting where
  r := (mappingCone.snd f).v n n (add_zero n)
  s := (shiftX n).hom ≫ (mappingCone.inl f).v (n + 1) n (by omega)
  f_r := by
    change (mappingCone.inr f).f n ≫ (mappingCone.snd f).v n n (add_zero n) = 𝟙 _
    exact mappingCone.inr_f_snd_v f n
  s_g := by
    change ((shiftX n).hom ≫ (mappingCone.inl f).v (n + 1) n (by omega)) ≫
      coneProjection.f n = 𝟙 _
    rw [Category.assoc, coneProjection_inl]
    exact (shiftX n).hom_inv_id
  id := by
    change (mappingCone.snd f).v n n (add_zero n) ≫ (mappingCone.inr f).f n +
      coneProjection.f n ≫
        ((shiftX n).hom ≫ (mappingCone.inl f).v (n + 1) n (by omega)) = 𝟙 (M.X n)
    apply (mappingCone.ext_from_iff f (n + 1) n rfl _ _).2
    constructor
    · simp only [comp_add, Category.assoc, mappingCone.inl_v_snd_v, zero_comp,
        zero_add, coneProjection_inl_assoc, Iso.inv_hom_id_assoc, Category.comp_id]
    · simp only [comp_add, Category.assoc, mappingCone.inr_f_snd_v, Category.id_comp,
        coneProjection_inr_assoc, zero_comp, add_zero, Category.comp_id]

private theorem hS : S.ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact S (fun n => (splitDegree n).shortExact)

universe w

private def cycleClass
    {A : ModuleCat.{w} ℤ} (Q : CochainComplex (ModuleCat.{w} ℤ) ℤ)
    (i j : ℤ) (hj : c.next i = j) (t : A ⟶ Q.X i)
    (ht : t ≫ Q.d i j = 0) (a : A) : Q.homology i :=
  (Q.homologyπ i).hom ((Q.liftCycles t j hj ht).hom a)

private def zeroIncomingDecode
    (Q : CochainComplex (ModuleCat.{w} ℤ) ℤ) (i : ℤ)
    (hi : Q.d (c.prev i) i = 0) : Q.homology i ⟶ Q.X i :=
  (Q.isoHomologyπ (c.prev i) i rfl hi).inv ≫ Q.iCycles i

private theorem zeroIncomingDecode_value
    {A : ModuleCat.{w} ℤ} (Q : CochainComplex (ModuleCat.{w} ℤ) ℤ)
    (i j : ℤ) (hj : c.next i = j) (hi : Q.d (c.prev i) i = 0)
    (t : A ⟶ Q.X i) (ht : t ≫ Q.d i j = 0) (a : A) :
    (zeroIncomingDecode Q i hi).hom (cycleClass Q i j hj t ht a) = t.hom a := by
  let z : Q.cycles i := (Q.liftCycles t j hj ht).hom a
  have hp := ConcreteCategory.congr_hom
    (Q.isoHomologyπ_hom_inv_id (c.prev i) i rfl hi) z
  change (Q.isoHomologyπ (c.prev i) i rfl hi).inv.hom
    ((Q.homologyπ i).hom z) = z at hp
  have hv := congrArg (Q.iCycles i).hom hp
  change (zeroIncomingDecode Q i hi).hom (cycleClass Q i j hj t ht a) =
    (Q.iCycles i).hom z at hv
  have ht' := ConcreteCategory.congr_hom (Q.liftCycles_i t j hj ht) a
  exact hv.trans ht'

private def x₂ : K.X 0 ⟶ M.X (-1) := (mappingCone.inl f).v 0 (-1) rfl
private def x₃ : K.X 0 ⟶ P.X (-1) := x₂ ≫ S.g.f (-1)
private def x₁ : K.X 0 ⟶ K.X 0 := f.f 0

private theorem hx₁ : x₁ ≫ S.f.f 0 = x₂ ≫ M.d (-1) 0 := by
  have hd := mappingCone.inl_v_d f 0 (-1) 1 rfl rfl
  rw [K_d, zero_comp, sub_zero] at hd
  exact hd.symm

private theorem hx₃ : x₃ ≫ P.d (-1) 0 = 0 := by
  change (x₂ ≫ S.g.f (-1)) ≫ S.X₃.d (-1) 0 = 0
  rw [Category.assoc, S.g.comm, ← Category.assoc, ← hx₁, Category.assoc]
  have hz : S.f.f 0 ≫ S.g.f 0 = 0 := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
      HomologicalComplex.congr_hom S.zero 0
  rw [hz, comp_zero]

private theorem closed_x₁ : x₁ ≫ K.d 0 1 = 0 := by rw [K_d, comp_zero]
private theorem nextMinusOne : c.next (-1) = 0 := c.next_eq' (show c.Rel (-1) 0 from rfl)
private theorem nextZero : c.next 0 = 1 := c.next_eq' (show c.Rel 0 1 from rfl)

private def sourceClass : P.homology (-1) :=
  cycleClass P (-1) 0 nextMinusOne x₃ hx₃ (1 : K.X 0)
private def targetClass : K.homology 0 :=
  cycleClass K 0 1 nextZero x₁ closed_x₁ (1 : K.X 0)

private theorem delta_source :
    (hS.δ (-1) 0 (show c.Rel (-1) 0 from rfl)).hom sourceClass = targetClass := by
  have h := ConcreteCategory.congr_hom
    (hS.δ_eq (-1) 0 (show c.Rel (-1) 0 from rfl)
      x₃ hx₃ x₂ rfl x₁ hx₁ 1 nextZero) (1 : K.X 0)
  exact h

private theorem target_value :
    (zeroIncomingDecode K 0 (K_d (c.prev 0) 0)).hom targetClass = (3 : ZMod 9) := by
  have h := zeroIncomingDecode_value K 0 1 nextZero (K_d (c.prev 0) 0)
    x₁ closed_x₁ (1 : K.X 0)
  change (zeroIncomingDecode K 0 (K_d (c.prev 0) 0)).hom targetClass = q.hom 1 at h
  exact h.trans (by rw [q_apply]; norm_num)

-- The positive projection fixes the actual sign; coefficient3 is nonzero in ℤ/9.
private theorem P_d (i j : ℤ) : P.d i j = 0 := by
  change (1 : ℤ).negOnePow • K.d (i + 1) (j + 1) = 0
  rw [K_d, smul_zero]

private theorem x₃_projection : x₃ = (shiftX (-1)).inv := by
  change (mappingCone.inl f).v 0 (-1) rfl ≫ coneProjection.f (-1) = (shiftX (-1)).inv
  exact coneProjection_inl (-1)

private theorem q_square : q ≫ q = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change q.hom (q.hom x) = 0
  rw [q_apply, q_apply, ← mul_assoc]
  change ((3 : ZMod 9) * 3) * x = 0
  rw [show (3 : ZMod 9) * 3 = 0 by decide, zero_mul]

private def middleMap : K.X 0 ⟶ M.X (-1) := q ≫ x₂

private theorem middle_closed : middleMap ≫ M.d (-1) 0 = 0 := by
  change (q ≫ x₂) ≫ M.d (-1) 0 = 0
  rw [Category.assoc, ← hx₁, ← Category.assoc]
  change (q ≫ q) ≫ S.f.f 0 = 0
  rw [q_square, zero_comp]

private def middleClass : M.homology (-1) :=
  cycleClass M (-1) 0 nextMinusOne middleMap middle_closed (1 : K.X 0)

private theorem cycleClass_map
    {A : ModuleCat.{w} ℤ} {Q R : CochainComplex (ModuleCat.{w} ℤ) ℤ}
    (v : Q ⟶ R) (i j : ℤ) (hj : c.next i = j) (t : A ⟶ Q.X i)
    (ht : t ≫ Q.d i j = 0) (a : A) :
    (HomologicalComplex.homologyMap v i).hom (cycleClass Q i j hj t ht a) =
      cycleClass R i j hj (t ≫ v.f i)
        (by rw [Category.assoc, v.comm, ← Category.assoc, ht, zero_comp]) a := by
  have h : (Q.liftCycles t j hj ht ≫ Q.homologyπ i) ≫
      HomologicalComplex.homologyMap v i =
    R.liftCycles (t ≫ v.f i) j hj
      (by rw [Category.assoc, v.comm, ← Category.assoc, ht, zero_comp]) ≫ R.homologyπ i := by
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
      HomologicalComplex.liftCycles_comp_cyclesMap]
  exact ConcreteCategory.congr_hom h a

private def middleDetect : M.homology (-1) ⟶ K.X 0 :=
  HomologicalComplex.homologyMap S.g (-1) ≫
    zeroIncomingDecode P (-1) (P_d (c.prev (-1)) (-1)) ≫ (shiftX (-1)).hom

private theorem middle_value : middleDetect.hom middleClass = (3 : ZMod 9) := by
  have hm : middleMap ≫ S.g.f (-1) = q ≫ x₃ := Category.assoc _ _ _
  have hmap := cycleClass_map S.g (-1) 0 nextMinusOne middleMap middle_closed (1 : K.X 0)
  have hv := zeroIncomingDecode_value P (-1) 0 nextMinusOne (P_d (c.prev (-1)) (-1))
    (middleMap ≫ S.g.f (-1))
    (by rw [Category.assoc, S.g.comm, ← Category.assoc, middle_closed, zero_comp])
    (1 : K.X 0)
  change (shiftX (-1)).hom.hom
    ((zeroIncomingDecode P (-1) (P_d (c.prev (-1)) (-1))).hom
      ((HomologicalComplex.homologyMap S.g (-1)).hom
        (cycleClass M (-1) 0 nextMinusOne middleMap middle_closed (1 : K.X 0)))) =
      (3 : ZMod 9)
  rw [hmap, hv, hm, x₃_projection]
  change (shiftX (-1)).hom.hom ((shiftX (-1)).inv.hom (q.hom 1)) = _
  have hi := ConcreteCategory.congr_hom (shiftX (-1)).inv_hom_id (q.hom 1)
  exact hi.trans (by rw [q_apply]; norm_num)

-- The actual cone has nonzero homology; no exactness of its underlying complex is assumed.
private abbrev D := ModuleCat.{1} ℤ
private abbrev U : C ⥤ D := ModuleCat.uliftFunctor.{1, 0} ℤ
private theorem hki : c.Rel (-2) (-1) := by decide
private theorem hij : c.Rel (-1) 0 := by decide

private abbrev Q : ShortComplex.ShortExactSequences (CochainComplex C ℤ) := ⟨S, hS⟩
private def scalarMap (n : ℕ) : S ⟶ S := n • 𝟙 S
private def scalarArrow (n : ℕ) : Q ⟶ Q := ⟨scalarMap n⟩
private def diagram : WalkingParallelPair ⥤
    ShortComplex.ShortExactSequences (CochainComplex C ℤ) :=
  parallelPair (scalarArrow 2) (scalarArrow 3)

private abbrev LFunctor :=
  homologyExtensionFunctor (C := C) (-2) (-1) 0 hki hij ⋙
    ShortComplex.mapFunctor U (fun V hV => hV.map_of_exact U)
private abbrev RFunctor :=
  ShortComplex.mapFunctor (U.mapHomologicalComplex c)
      (fun V hV => hV.map_of_exact (U.mapHomologicalComplex c)) ⋙
    homologyExtensionFunctor (C := D) (-2) (-1) 0 hki hij
private abbrev comparison : LFunctor ≅ RFunctor :=
  homologyExtensionFunctorIso U (-2) (-1) 0 hki hij
private abbrev diagramComparison := Functor.isoWhiskerLeft diagram comparison

private theorem scalar_homology (n : ℕ) :
    HomologicalComplex.homologyMap (scalarMap n).τ₃ (-1) =
      n • (𝟙 (P.homology (-1))) := by
  have hτ : (scalarMap n).τ₃ = n • (𝟙 P) := by
    change (n • (𝟙 S)).τ₃ = n • (𝟙 P)
    induction n with
    | zero => rw [zero_nsmul, ShortComplex.zero_τ₃, zero_nsmul]
    | succ n ih =>
      rw [succ_nsmul, ShortComplex.add_τ₃, ih, ShortComplex.id_τ₃, succ_nsmul]
  rw [hτ]
  change (HomologicalComplex.homologyFunctor C c (-1)).map (n • (𝟙 P)) = _
  rw [Functor.map_nsmul, Functor.map_id]

private theorem scalar_delta_value (n : ℕ) :
    (zeroIncomingDecode K 0 (K_d (c.prev 0) 0)).hom
      ((hS.δ (-1) 0 (show c.Rel (-1) 0 from rfl)).hom
        ((HomologicalComplex.homologyMap (scalarMap n).τ₃ (-1)).hom sourceClass)) =
      n • (3 : ZMod 9) := by
  rw [scalar_homology]
  change (zeroIncomingDecode K 0 (K_d (c.prev 0) 0)).hom
    ((hS.δ (-1) 0 hij).hom (n • sourceClass)) = _
  rw [map_nsmul, delta_source, map_nsmul, target_value]

private abbrev E := hS.homologyExtensionSequence (-2) (-1) 0 hki hij
private abbrev eMiddle := (HomologicalComplex.mapHomologyFunctorIso (-1) U).app M
private def middleDecode :
    ((RFunctor.obj Q).obj).X₂ ⟶ U.obj (K.X 0) :=
  eMiddle.hom ≫ U.map middleDetect

private theorem comparison_middle_value :
    middleDecode.hom ((comparison.app Q).hom.hom.τ₂.hom (ULift.up middleClass)) =
      ULift.up (3 : ZMod 9) := by
  have ht : (comparison.app Q).hom.hom.τ₂ ≫ middleDecode = U.map middleDetect := by
    rw [homologyExtensionFunctorIso_app_hom, homologyExtensionMapFunctorIso_hom_τ₂]
    unfold middleDecode
    change eMiddle.inv ≫ (eMiddle.hom ≫ U.map middleDetect) = U.map middleDetect
    rw [← Category.assoc, eMiddle.inv_hom_id, Category.id_comp]
  have hv := ConcreteCategory.congr_hom ht (ULift.up middleClass)
  change middleDecode.hom ((comparison.app Q).hom.hom.τ₂.hom (ULift.up middleClass)) =
    ULift.up (middleDetect.hom middleClass) at hv
  exact hv.trans (congrArg ULift.up middle_value)

-- The two actual parallel source maps distinguish a nonzero connecting value from zero.
example :
    (zeroIncomingDecode K 0 (K_d (c.prev 0) 0)).hom
      ((hS.δ (-1) 0 (show c.Rel (-1) 0 from rfl)).hom
        ((HomologicalComplex.homologyMap (scalarMap 2).τ₃ (-1)).hom sourceClass)) =
      (6 : ZMod 9) := by
  exact (scalar_delta_value 2).trans (show (2 : ℕ) • (3 : ZMod 9) = 6 by decide)

example :
    (zeroIncomingDecode K 0 (K_d (c.prev 0) 0)).hom
      ((hS.δ (-1) 0 (show c.Rel (-1) 0 from rfl)).hom
        ((HomologicalComplex.homologyMap (scalarMap 3).τ₃ (-1)).hom sourceClass)) =
      (0 : ZMod 9) := by
  exact (scalar_delta_value 3).trans (show (3 : ℕ) • (3 : ZMod 9) = 0 by decide)

example :
    (HomologicalComplex.homologyMap (scalarMap 2).τ₃ (-1)).hom sourceClass ≠ 0 := by
  intro h
  have hv := congrArg
    (fun x : P.homology (-1) => (zeroIncomingDecode K 0 (K_d (c.prev 0) 0)).hom
      ((hS.δ (-1) 0 hij).hom x)) h
  have hd : (2 : ℕ) • (3 : ZMod 9) = 0 := (scalar_delta_value 2).symm.trans
    (hv.trans (by rw [map_zero, map_zero]))
  exact (by decide : (2 : ℕ) • (3 : ZMod 9) ≠ 0) hd

example : middleClass ≠ 0 := by
  intro h
  have hv := congrArg middleDetect.hom h
  rw [middle_value, map_zero] at hv
  exact (by decide : (3 : ZMod 9) ≠ 0) hv

example :
    (diagram ⋙ LFunctor).map WalkingParallelPairHom.left ≫
        diagramComparison.hom.app WalkingParallelPair.one =
      diagramComparison.hom.app WalkingParallelPair.zero ≫
        (diagram ⋙ RFunctor).map WalkingParallelPairHom.left :=
  diagramComparison.hom.naturality WalkingParallelPairHom.left

example :
    (diagram ⋙ LFunctor).map WalkingParallelPairHom.right ≫
        diagramComparison.hom.app WalkingParallelPair.one =
      diagramComparison.hom.app WalkingParallelPair.zero ≫
        (diagram ⋙ RFunctor).map WalkingParallelPairHom.right :=
  diagramComparison.hom.naturality WalkingParallelPairHom.right

example :
    middleDecode.hom ((diagramComparison.app WalkingParallelPair.zero).hom.hom.τ₂.hom
      (ULift.up middleClass)) = ULift.up (3 : ZMod 9) := comparison_middle_value

private abbrev J := Discrete (ULift.{1} PUnit)
private abbrev select : J ⥤ WalkingParallelPair := (Functor.const J).obj WalkingParallelPair.zero
private abbrev probe : J := Discrete.mk (ULift.up PUnit.unit)
private abbrev reindexed := Functor.isoWhiskerLeft select diagramComparison

-- Precomposition from a Type1 category uses the same actual component map.
example : (reindexed.app probe).hom.hom =
    (homologyExtensionMapFunctorIso hS U (-2) (-1) 0 hki hij).hom := by
  exact homologyExtensionFunctorIso_app_hom U (-2) (-1) 0 hki hij Q

example :
    middleDecode.hom ((reindexed.app probe).hom.hom.τ₂.hom (ULift.up middleClass)) =
      ULift.up (3 : ZMod 9) := comparison_middle_value

end HomologyExtensionDiagramTests
