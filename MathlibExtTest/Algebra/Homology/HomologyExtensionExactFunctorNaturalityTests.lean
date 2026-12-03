/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologyExtensionExactFunctorNaturality
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Module.ULift
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Nonzero connecting maps and coefficient transformations

The constant zero-differential complex with coefficient ℤ/9 has a degreewise
multiplication-by-3 endomorphism. Its native mapping cone is not exact. The short
exact cone sequence uses the positive first projection; its connecting map carries
the class of 1 to the class of 3. Nested and direct carrier lifting into Type 2 are
related by the natural doubling transformation, so both connecting routes give 6.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex
open CochainComplex.HomComplex
open CategoryTheory.ShortComplex.ShortExact

namespace HomologyExtensionExactFunctorNaturalityTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev D := ModuleCat.{2} ℤ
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

private abbrev S : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (mappingCone.inr f) (-(mappingCone.triangle f).mor₃) (by
    apply HomologicalComplex.hom_ext
    intro n
    rw [HomologicalComplex.comp_f, HomologicalComplex.neg_f_apply, comp_neg,
      mappingCone.inr_f_triangle_mor₃_f, neg_zero]
    exact (HomologicalComplex.zero_f_apply (C := K) (D := P) n).symm)

private def splitDegree (n : ℤ) : (S.map (HomologicalComplex.eval C c n)).Splitting where
  r := (mappingCone.snd f).v n n (add_zero n)
  s := (shiftX n).hom ≫ (mappingCone.inl f).v (n + 1) n (by omega)
  f_r := by
    change (mappingCone.inr f).f n ≫ (mappingCone.snd f).v n n (add_zero n) = 𝟙 _
    exact mappingCone.inr_f_snd_v f n
  s_g := by
    change ((shiftX n).hom ≫ (mappingCone.inl f).v (n + 1) n (by omega)) ≫
      (-(mappingCone.triangle f).mor₃.f n) = 𝟙 _
    simp only [Category.assoc, comp_neg, mappingCone.inl_v_triangle_mor₃_f, neg_neg]
    exact (shiftX n).hom_inv_id
  id := by
    let rr : M.X n ⟶ K.X n := (mappingCone.snd f).v n n (add_zero n)
    let ss : P.X n ⟶ M.X n :=
      (shiftX n).hom ≫ (mappingCone.inl f).v (n + 1) n (by omega)
    let gg : M.X n ⟶ P.X n := -(mappingCone.triangle f).mor₃.f n
    have hleft : (mappingCone.inl f).v (n + 1) n (by omega) ≫ rr = 0 :=
      mappingCone.inl_v_snd_v f (n + 1) n (by omega)
    have hright : (mappingCone.inr f).f n ≫ rr = 𝟙 _ :=
      mappingCone.inr_f_snd_v f n
    have hpositive : (mappingCone.inl f).v (n + 1) n (by omega) ≫ gg =
        (shiftX n).inv := by
      change (mappingCone.inl f).v (n + 1) n (by omega) ≫
        (-(mappingCone.triangle f).mor₃.f n) = (shiftX n).inv
      rw [comp_neg, mappingCone.inl_v_triangle_mor₃_f, neg_neg]
      all_goals rfl
    have hzero : (mappingCone.inr f).f n ≫ gg = 0 := by
      change (mappingCone.inr f).f n ≫ (-(mappingCone.triangle f).mor₃.f n) = 0
      rw [comp_neg, mappingCone.inr_f_triangle_mor₃_f, neg_zero]
    change rr ≫ (mappingCone.inr f).f n + gg ≫ ss = 𝟙 (M.X n)
    apply (mappingCone.ext_from_iff f (n + 1) n rfl _ _).2
    constructor
    · rw [comp_add, ← Category.assoc, hleft, zero_comp, zero_add,
        ← Category.assoc, hpositive, Category.comp_id]
      change (shiftX n).inv ≫
        ((shiftX n).hom ≫ (mappingCone.inl f).v (n + 1) n (by omega)) =
          (mappingCone.inl f).v (n + 1) n (by omega)
      exact (Category.assoc (shiftX n).inv (shiftX n).hom
        ((mappingCone.inl f).v (n + 1) n (by omega))).symm.trans
        ((congrArg (fun t => t ≫ (mappingCone.inl f).v (n + 1) n (by omega))
          (shiftX n).inv_hom_id).trans
            (Category.id_comp ((mappingCone.inl f).v (n + 1) n (by omega))))
    · rw [comp_add, ← Category.assoc, hright, Category.id_comp,
        ← Category.assoc, hzero, zero_comp, add_zero, Category.comp_id]

private theorem hS : S.ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact S (fun n => (splitDegree n).shortExact)

private abbrev U₁ := ModuleCat.uliftFunctor.{1, 0} ℤ
private abbrev U₂ := ModuleCat.uliftFunctor.{2, 1} ℤ
private abbrev F : C ⥤ D := U₁ ⋙ U₂
private abbrev G : C ⥤ D := ModuleCat.uliftFunctor.{2, 0} ℤ

private def flatten (X : C) : F.obj X ⟶ G.obj X := by
  letI : AddCommGroup (F.obj X) := (F.obj X).isAddCommGroup
  letI : Module ℤ (F.obj X) := (F.obj X).isModule
  letI : AddCommGroup (G.obj X) := (G.obj X).isAddCommGroup
  letI : Module ℤ (G.obj X) := (G.obj X).isModule
  exact ModuleCat.ofHom (R := ℤ) (X := F.obj X) (Y := G.obj X)
    { toFun := fun x => ULift.up x.down.down
      map_add' := by intro x y; rfl
      map_smul' := by intro n x; rfl }

private def θ : F ⟶ G where
  app := flatten
  naturality := by
    intro X Y t
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

private def τ : F ⟶ G := θ + θ
private def σ : G ⟶ G := 𝟙 G + 𝟙 G

private theorem τ_apply (X : C) (x : X) :
    (τ.app X).hom (ULift.up (ULift.up x)) = ULift.up (x + x) := by
  change (ULift.up (x + x) : G.obj X) = ULift.up (x + x)
  rfl

private theorem σ_apply (X : C) (x : X) :
    (σ.app X).hom (ULift.up x) = ULift.up (x + x) := rfl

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
example : q.hom (1 : ZMod 9) = 3 := by rw [q_apply]; norm_num

example : (hS.δ (-1) 0 (show c.Rel (-1) 0 from rfl)).hom sourceClass = targetClass :=
  delta_source

example : (zeroIncomingDecode K 0 (K_d (c.prev 0) 0)).hom
    ((hS.δ (-1) 0 (show c.Rel (-1) 0 from rfl)).hom sourceClass) = (3 : ZMod 9) := by
  rw [delta_source]
  exact target_value

example : targetClass ≠ 0 := by
  intro h
  have hv := congrArg (zeroIncomingDecode K 0 (K_d (c.prev 0) 0)).hom h
  rw [target_value, map_zero] at hv
  exact (by decide : (3 : ZMod 9) ≠ 0) hv

example : sourceClass ≠ 0 := by
  intro h
  let δ : P.homology (-1) ⟶ K.homology 0 :=
    hS.δ (-1) 0 (show c.Rel (-1) 0 from rfl)
  have hδ : δ.hom sourceClass = 0 :=
    (congrArg δ.hom h).trans δ.hom.map_zero
  have ht : targetClass = 0 := delta_source.symm.trans hδ
  let d := zeroIncomingDecode K 0 (K_d (c.prev 0) 0)
  have hv : (3 : ZMod 9) = 0 :=
    target_value.symm.trans ((congrArg d.hom ht).trans d.hom.map_zero)
  exact (by decide : (3 : ZMod 9) ≠ 0) hv

example : (τ.app N).hom (ULift.up (ULift.up (1 : ZMod 9))) = ULift.up (2 : ZMod 9) := by
  exact (τ_apply N (1 : ZMod 9)).trans
    (congrArg (ULift.up : ZMod 9 → ULift.{2} (ZMod 9))
      (by decide : (1 : ZMod 9) + 1 = 2))

example : (σ.app N).hom ((τ.app N).hom (ULift.up (ULift.up (1 : ZMod 9)))) =
    ULift.up (4 : ZMod 9) := by
  exact (congrArg (σ.app N).hom (τ_apply N (1 : ZMod 9))).trans
    ((σ_apply N ((1 : ZMod 9) + 1)).trans
      (congrArg (ULift.up : ZMod 9 → ULift.{2} (ZMod 9))
        (by decide : ((1 : ZMod 9) + 1) + ((1 : ZMod 9) + 1) = 4)))

private theorem P_d (i j : ℤ) : P.d i j = 0 := by
  change Int.negOnePow (1 : ℤ) • K.d (i + 1) (j + 1) = 0
  rw [K_d, smul_zero]

private theorem x₃_projection : x₃ = (shiftX (-1)).inv := by
  change (mappingCone.inl f).v 0 (-1) rfl ≫
    (-(mappingCone.triangle f).mor₃.f (-1)) = (shiftX (-1)).inv
  rw [comp_neg, mappingCone.inl_v_triangle_mor₃_f, neg_neg]
  all_goals rfl

private theorem q_square : q ≫ q = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change q.hom (q.hom x) = 0
  have hzero : (3 : ZMod 9) * 3 = 0 := by decide
  rw [q_apply, q_apply, ← mul_assoc, hzero, zero_mul]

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
  let v : M ⟶ P := S.g
  have hm : middleMap ≫ v.f (-1) = q ≫ x₃ := Category.assoc _ _ _
  have hmap := cycleClass_map v (-1) 0 nextMinusOne middleMap middle_closed (1 : K.X 0)
  have hv := zeroIncomingDecode_value P (-1) 0 nextMinusOne (P_d (c.prev (-1)) (-1))
    (middleMap ≫ v.f (-1))
    (by rw [P_d, comp_zero])
    (1 : K.X 0)
  change (shiftX (-1)).hom.hom
    ((zeroIncomingDecode P (-1) (P_d (c.prev (-1)) (-1))).hom
      ((HomologicalComplex.homologyMap v (-1)).hom
        (cycleClass M (-1) 0 nextMinusOne middleMap middle_closed (1 : K.X 0)))) =
      (3 : ZMod 9)
  rw [hmap, hv, hm, x₃_projection]
  change (shiftX (-1)).hom.hom ((shiftX (-1)).inv.hom (q.hom 1)) = _
  have hi := ConcreteCategory.congr_hom (shiftX (-1)).inv_hom_id (q.hom 1)
  exact hi.trans (by rw [q_apply]; norm_num)

-- The actual cone has nonzero homology; no exactness of its underlying complex is assumed.
example : middleDetect.hom middleClass = (3 : ZMod 9) := middle_value

example : middleClass ≠ 0 := by
  intro h
  have hv := congrArg middleDetect.hom h
  rw [middle_value, map_zero] at hv
  exact (by decide : (3 : ZMod 9) ≠ 0) hv

private theorem mappedClosed (T : C ⥤ D) [T.PreservesZeroMorphisms]
    {A : C} (Q : CochainComplex C ℤ) (i j : ℤ) (t : A ⟶ Q.X i)
    (ht : t ≫ Q.d i j = 0) :
    T.map t ≫ ((T.mapHomologicalComplex c).obj Q).d i j = 0 := by
  change T.map t ≫ T.map (Q.d i j) = 0
  rw [← T.map_comp, ht, Functor.map_zero]

private def coefficientClass (T : C ⥤ D) [T.PreservesZeroMorphisms]
    {A : C} (Q : CochainComplex C ℤ) (i j : ℤ) (hj : c.next i = j)
    (t : A ⟶ Q.X i) (ht : t ≫ Q.d i j = 0) (a : T.obj A) :
    ((T.mapHomologicalComplex c).obj Q).homology i :=
  cycleClass ((T.mapHomologicalComplex c).obj Q) i j hj (T.map t)
    (mappedClosed T Q i j t ht) a

private theorem coefficientClass_transformation {A : C} (Q : CochainComplex C ℤ)
    (i j : ℤ) (hj : c.next i = j) (t : A ⟶ Q.X i)
    (ht : t ≫ Q.d i j = 0) (a : F.obj A) :
    (HomologicalComplex.homologyMap ((τ.mapHomologicalComplex c).app Q) i).hom
        (coefficientClass F Q i j hj t ht a) =
      coefficientClass G Q i j hj t ht ((τ.app A).hom a) := by
  let QF := (F.mapHomologicalComplex c).obj Q
  let QG := (G.mapHomologicalComplex c).obj Q
  let φ : QF ⟶ QG := (τ.mapHomologicalComplex c).app Q
  let hF := mappedClosed F Q i j t ht
  let hG := mappedClosed G Q i j t ht
  have hc : QF.liftCycles (F.map t) j hj hF ≫ HomologicalComplex.cyclesMap φ i =
      τ.app A ≫ QG.liftCycles (G.map t) j hj hG := by
    apply (cancel_mono (QG.iCycles i)).1
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc,
      HomologicalComplex.liftCycles_i, Category.assoc, HomologicalComplex.liftCycles_i]
    exact τ.naturality t
  have hh : (QF.liftCycles (F.map t) j hj hF ≫ QF.homologyπ i) ≫
        HomologicalComplex.homologyMap φ i =
      τ.app A ≫ (QG.liftCycles (G.map t) j hj hG ≫ QG.homologyπ i) := by
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
      hc, Category.assoc]
  exact ConcreteCategory.congr_hom hh a

private def coefficientSource (T : C ⥤ D) [T.PreservesZeroMorphisms] (a : T.obj (K.X 0)) :=
  coefficientClass T P (-1) 0 nextMinusOne x₃ hx₃ a

private def coefficientTarget (T : C ⥤ D) [T.PreservesZeroMorphisms] (a : T.obj (K.X 0)) :=
  coefficientClass T K 0 1 nextZero x₁ closed_x₁ a

private theorem coefficient_delta (T : C ⥤ D)
    [T.PreservesZeroMorphisms] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (a : T.obj (K.X 0)) :
    ((hS.map_of_exact (T.mapHomologicalComplex c)).δ (-1) 0
      (show c.Rel (-1) 0 from rfl)).hom (coefficientSource T a) =
        coefficientTarget T a := by
  let ST := S.map (T.mapHomologicalComplex c)
  let hT : ST.ShortExact := hS.map_of_exact (T.mapHomologicalComplex c)
  have h₂ : T.map x₂ ≫ ST.g.f (-1) = T.map x₃ := by
    change T.map x₂ ≫ T.map (S.g.f (-1)) = T.map x₃
    exact (T.map_comp _ _).symm
  have h₁ : T.map x₁ ≫ ST.f.f 0 = T.map x₂ ≫ ST.X₂.d (-1) 0 := by
    change T.map x₁ ≫ T.map (S.f.f 0) = T.map x₂ ≫ T.map (M.d (-1) 0)
    rw [← T.map_comp, hx₁, T.map_comp]
  have hh := ConcreteCategory.congr_hom
    (hT.δ_eq (-1) 0 (show c.Rel (-1) 0 from rfl)
      (T.map x₃) (mappedClosed T P (-1) 0 x₃ hx₃)
      (T.map x₂) h₂ (T.map x₁) h₁ 1 nextZero) a
  exact hh

private theorem mapped_K_d (T : C ⥤ D) [T.PreservesZeroMorphisms] (i j : ℤ) :
    ((T.mapHomologicalComplex c).obj K).d i j = 0 := by
  change T.map (K.d i j) = 0
  rw [K_d, Functor.map_zero]

private def coefficientDecode (T : C ⥤ D) [T.PreservesZeroMorphisms] :
    ((T.mapHomologicalComplex c).obj K).homology 0 ⟶ T.obj (K.X 0) :=
  zeroIncomingDecode ((T.mapHomologicalComplex c).obj K) 0
    (mapped_K_d T (c.prev 0) 0)

private theorem coefficient_target_value (T : C ⥤ D) [T.PreservesZeroMorphisms]
    (a : T.obj (K.X 0)) :
    (coefficientDecode T).hom (coefficientTarget T a) = (T.map x₁).hom a :=
  zeroIncomingDecode_value ((T.mapHomologicalComplex c).obj K) 0 1 nextZero
    (mapped_K_d T (c.prev 0) 0) (T.map x₁) (mappedClosed T K 0 1 x₁ closed_x₁) a

private def unitF : F.obj (K.X 0) := ULift.up (ULift.up (1 : ZMod 9))
private def unitG : G.obj (K.X 0) := ULift.up (1 : ZMod 9)

private theorem source_transformation :
    (HomologicalComplex.homologyMap ((τ.mapHomologicalComplex c).app P) (-1)).hom
        (coefficientSource F unitF) =
      coefficientSource G ((τ.app (K.X 0)).hom unitF) :=
  coefficientClass_transformation P (-1) 0 nextMinusOne x₃ hx₃ unitF

private theorem target_transformation :
    (HomologicalComplex.homologyMap ((τ.mapHomologicalComplex c).app K) 0).hom
        (coefficientTarget F unitF) =
      coefficientTarget G ((τ.app (K.X 0)).hom unitF) :=
  coefficientClass_transformation K 0 1 nextZero x₁ closed_x₁ unitF

private theorem six_value :
    (coefficientDecode G).hom
      (coefficientTarget G ((τ.app (K.X 0)).hom unitF)) = ULift.up (6 : ZMod 9) := by
  apply (coefficient_target_value G ((τ.app (K.X 0)).hom unitF)).trans
  change (ULift.up (q.hom ((1 : ZMod 9) + 1)) : ULift.{2} (ZMod 9)) = ULift.up 6
  exact congrArg (ULift.up : ZMod 9 → ULift.{2} (ZMod 9))
    ((q_apply ((1 : ZMod 9) + 1)).trans
      (by decide : (3 : ZMod 9) * ((1 : ZMod 9) + 1) = 6))

-- Both naturality routes contain the real connecting map and the nonzero coefficient 6.
example :
    (coefficientDecode G).hom
      (((hS.map_of_exact (G.mapHomologicalComplex c)).δ (-1) 0
        (show c.Rel (-1) 0 from rfl)).hom
          ((HomologicalComplex.homologyMap ((τ.mapHomologicalComplex c).app P) (-1)).hom
            (coefficientSource F unitF))) = ULift.up (6 : ZMod 9) := by
  exact (congrArg
    (fun z => (coefficientDecode G).hom
      (((hS.map_of_exact (G.mapHomologicalComplex c)).δ (-1) 0
        (show c.Rel (-1) 0 from rfl)).hom z)) source_transformation).trans
    ((congrArg (coefficientDecode G).hom
      (coefficient_delta G ((τ.app (K.X 0)).hom unitF))).trans six_value)

example :
    (coefficientDecode G).hom
      ((HomologicalComplex.homologyMap ((τ.mapHomologicalComplex c).app K) 0).hom
        (((hS.map_of_exact (F.mapHomologicalComplex c)).δ (-1) 0
          (show c.Rel (-1) 0 from rfl)).hom (coefficientSource F unitF))) =
            ULift.up (6 : ZMod 9) := by
  exact (congrArg
    (fun z => (coefficientDecode G).hom
      ((HomologicalComplex.homologyMap ((τ.mapHomologicalComplex c).app K) 0).hom z))
      (coefficient_delta F unitF)).trans
    ((congrArg (coefficientDecode G).hom target_transformation).trans six_value)

example : coefficientTarget G ((τ.app (K.X 0)).hom unitF) ≠ 0 := by
  intro h
  have hv := congrArg (coefficientDecode G).hom h
  rw [six_value, map_zero] at hv
  have hd := congrArg ULift.down hv
  exact (by decide : (6 : ZMod 9) ≠ 0) hd

-- The extension comparisons use the actual induced maps of this cone sequence.
example :
    (hS.homologyExtensionSequence (-2) (-1) 0 (by norm_num) (by norm_num)).mapNatTrans τ ≫
      (homologyExtensionMapFunctorIso hS G (-2) (-1) 0 (by norm_num) (by norm_num)).hom =
    (homologyExtensionMapFunctorIso hS F (-2) (-1) 0 (by norm_num) (by norm_num)).hom ≫
      homologyExtensionSequenceMap (S.mapNatTrans (τ.mapHomologicalComplex c))
        (hS.map_of_exact (F.mapHomologicalComplex c))
        (hS.map_of_exact (G.mapHomologicalComplex c)) (-2) (-1) 0 (by norm_num) (by norm_num) :=
  homologyExtensionMapFunctorIso_naturality_transformation hS F G τ
    (-2) (-1) 0 (by norm_num) (by norm_num)

example :
    (hS.homologyExtensionSequence (-2) (-1) 0 (by norm_num) (by norm_num)).mapNatTrans
      (τ ≫ σ) ≫
        (homologyExtensionMapFunctorIso hS G (-2) (-1) 0 (by norm_num) (by norm_num)).hom =
    (homologyExtensionMapFunctorIso hS F (-2) (-1) 0 (by norm_num) (by norm_num)).hom ≫
      (homologyExtensionSequenceMap (S.mapNatTrans (τ.mapHomologicalComplex c))
        (hS.map_of_exact (F.mapHomologicalComplex c))
        (hS.map_of_exact (G.mapHomologicalComplex c)) (-2) (-1) 0 (by norm_num) (by norm_num) ≫
      homologyExtensionSequenceMap (S.mapNatTrans (σ.mapHomologicalComplex c))
        (hS.map_of_exact (G.mapHomologicalComplex c))
        (hS.map_of_exact (G.mapHomologicalComplex c)) (-2) (-1) 0 (by norm_num) (by norm_num)) :=
  homologyExtensionMapFunctorIso_naturality_transformation_comp hS F G G τ σ
    (-2) (-1) 0 (by norm_num) (by norm_num)


-- The two outer comparisons are evaluated on independently formed nonzero quotient/kernel
-- points for the same multiplication-by-three cone.
private abbrev N3 : C := ModuleCat.of ℤ (ZMod 3)
private def reduceThree : N ⟶ N3 := ModuleCat.ofHom
  (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)).toAddMonoidHom.toIntLinearMap

private lemma q_reduceThree : q ≫ reduceThree = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let ρ := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
  change ρ (q.hom x) = 0
  rw [q_apply, map_mul]
  have hρ : ρ (3 : ZMod 9) = 0 := by decide
  rw [hρ, zero_mul]

private def lowerProjection : M.X 0 ⟶ N3 :=
  (mappingCone.snd f).v 0 0 (add_zero 0) ≫ reduceThree

private lemma lowerProjection_inr : S.f.f 0 ≫ lowerProjection = reduceThree := by
  change (mappingCone.inr f).f 0 ≫
    ((mappingCone.snd f).v 0 0 (add_zero 0) ≫ reduceThree) = reduceThree
  rw [← Category.assoc, mappingCone.inr_f_snd_v, Category.id_comp]

private lemma lowerIncoming : M.d (-1) 0 ≫ lowerProjection = 0 := by
  apply (mappingCone.ext_from_iff f 0 (-1) rfl _ _).2
  constructor
  · change x₂ ≫ (M.d (-1) 0 ≫ lowerProjection) = 0
    rw [← Category.assoc, ← hx₁, Category.assoc, lowerProjection_inr]
    change q ≫ reduceThree = 0
    exact q_reduceThree
  · change S.f.f (-1) ≫ (M.d (-1) 0 ≫ lowerProjection) = 0
    rw [← Category.assoc, S.f.comm, K_d, zero_comp, zero_comp]

private lemma lowerBoundary :
    (M.sc 0).toCycles ≫ (M.iCycles 0 ≫ lowerProjection) = 0 := by
  change (M.sc 0).toCycles ≫ ((M.sc 0).iCycles ≫ lowerProjection) = 0
  rw [← Category.assoc, CategoryTheory.ShortComplex.toCycles_i]
  change M.d (c.prev 0) 0 ≫ lowerProjection = 0
  have hp : c.prev (0 : ℤ) = (-1 : ℤ) := by
    change (ComplexShape.up ℤ).prev 0 = -1
    rw [CochainComplex.prev]
    rfl
  exact Eq.mpr (congrArg (fun i : ℤ => M.d i 0 ≫ lowerProjection = 0) hp) lowerIncoming

private def lowerDecoder : M.homology 0 ⟶ N3 :=
  (M.sc 0).descHomology (M.iCycles 0 ≫ lowerProjection) lowerBoundary

private lemma lowerDecoder_π :
    M.homologyπ 0 ≫ lowerDecoder = M.iCycles 0 ≫ lowerProjection :=
  (M.sc 0).π_descHomology (M.iCycles 0 ≫ lowerProjection) lowerBoundary

private def rawUnitCycles : K.X 0 ⟶ K.cycles 0 :=
  K.liftCycles (𝟙 (K.X 0)) 1 nextZero (by rw [K_d, comp_zero])

private lemma rawUnitCycles_i : rawUnitCycles ≫ K.iCycles 0 = 𝟙 (K.X 0) :=
  K.liftCycles_i (𝟙 (K.X 0)) 1 nextZero (by rw [K_d, comp_zero])

private def rawUnitClass : K.homology 0 :=
  (rawUnitCycles ≫ K.homologyπ 0).hom (1 : K.X 0)

private lemma rawUnitMiddleReader :
    rawUnitCycles ≫ K.homologyπ 0 ≫ HomologicalComplex.homologyMap S.f 0 ≫
      lowerDecoder = reduceThree := by
  have hπ : K.homologyπ 0 ≫ HomologicalComplex.homologyMap S.f 0 =
      HomologicalComplex.cyclesMap S.f 0 ≫ M.homologyπ 0 :=
    HomologicalComplex.homologyπ_naturality S.f 0
  have hc : rawUnitCycles ≫ HomologicalComplex.cyclesMap S.f 0 ≫ M.iCycles 0 =
      S.f.f 0 := by
    rw [HomologicalComplex.cyclesMap_i, ← Category.assoc, rawUnitCycles_i,
      Category.id_comp]
  calc
    rawUnitCycles ≫ K.homologyπ 0 ≫ HomologicalComplex.homologyMap S.f 0 ≫
        lowerDecoder =
      rawUnitCycles ≫ (K.homologyπ 0 ≫ HomologicalComplex.homologyMap S.f 0) ≫
        lowerDecoder := by simp only [Category.assoc]
    _ = rawUnitCycles ≫ (HomologicalComplex.cyclesMap S.f 0 ≫ M.homologyπ 0) ≫
        lowerDecoder := congrArg (fun z => rawUnitCycles ≫ z ≫ lowerDecoder) hπ
    _ = (rawUnitCycles ≫ HomologicalComplex.cyclesMap S.f 0) ≫
        (M.homologyπ 0 ≫ lowerDecoder) := by simp only [Category.assoc]
    _ = (rawUnitCycles ≫ HomologicalComplex.cyclesMap S.f 0) ≫
        (M.iCycles 0 ≫ lowerProjection) :=
      congrArg (fun z => (rawUnitCycles ≫ HomologicalComplex.cyclesMap S.f 0) ≫ z)
        lowerDecoder_π
    _ = (rawUnitCycles ≫ HomologicalComplex.cyclesMap S.f 0 ≫ M.iCycles 0) ≫
        lowerProjection := by simp only [Category.assoc]
    _ = S.f.f 0 ≫ lowerProjection := congrArg (fun z => z ≫ lowerProjection) hc
    _ = reduceThree := lowerProjection_inr

private abbrev δ₀ := hS.δ (-1) 0 (show c.Rel (-1) 0 from rfl)
private abbrev E₀ := hS.homologyExtensionSequence (-1) 0 1
  (show c.Rel (-1) 0 from rfl) (show c.Rel 0 1 from rfl)
private def rawCokernelClass : (cokernel δ₀ : C) := (cokernel.π δ₀).hom rawUnitClass
private def sourceCokernelReader : (cokernel δ₀ : C) ⟶ N3 := E₀.f ≫ lowerDecoder

private lemma sourceCokernelValue : sourceCokernelReader.hom rawCokernelClass = 1 := by
  have hπ : cokernel.π δ₀ ≫ sourceCokernelReader =
      HomologicalComplex.homologyMap S.f 0 ≫ lowerDecoder := by
    have he : cokernel.π δ₀ ≫ E₀.f = HomologicalComplex.homologyMap S.f 0 :=
      hS.homologyExtensionSequence_π_f (-1) 0 1
        (show c.Rel (-1) 0 from rfl) (show c.Rel 0 1 from rfl)
    exact (Category.assoc (cokernel.π δ₀) E₀.f lowerDecoder).symm.trans
      (congrArg (fun z => z ≫ lowerDecoder) he)
  have h : rawUnitCycles ≫ K.homologyπ 0 ≫ cokernel.π δ₀ ≫
      sourceCokernelReader = reduceThree := by
    rw [hπ]
    exact rawUnitMiddleReader
  have hv := ConcreteCategory.congr_hom h (1 : K.X 0)
  change sourceCokernelReader.hom rawCokernelClass = reduceThree.hom 1 at hv
  exact hv.trans (by change (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) 1 = 1; exact map_one _)

private abbrev hSG := hS.map_of_exact (G.mapHomologicalComplex c)
private abbrev EG₀ := hSG.homologyExtensionSequence (-1) 0 1
  (show c.Rel (-1) 0 from rfl) (show c.Rel 0 1 from rfl)
private abbrev eC := connectingCokernelMapFunctorIso hS G (-1) 0 (show c.Rel (-1) 0 from rfl)
private abbrev eE₀ := homologyExtensionMapFunctorIso hS G (-1) 0 1
  (show c.Rel (-1) 0 from rfl) (show c.Rel 0 1 from rfl)
private abbrev eM₀ := (HomologicalComplex.mapHomologyFunctorIso 0 G).app M
private def liftedCokernelClass : G.obj (cokernel δ₀) := ULift.up rawCokernelClass
private def targetCokernelReader : EG₀.X₁ ⟶ G.obj N3 :=
  EG₀.f ≫ eM₀.hom ≫ G.map lowerDecoder

private lemma cokernelReaderComparison :
    eC.hom ≫ targetCokernelReader = G.map sourceCokernelReader := by
  have h₁ : eE₀.hom.τ₁ = eC.hom :=
    homologyExtensionMapFunctorIso_hom_τ₁ hS G (-1) 0 1
      (show c.Rel (-1) 0 from rfl) (show c.Rel 0 1 from rfl)
  have h₂ : eE₀.hom.τ₂ = eM₀.inv :=
    homologyExtensionMapFunctorIso_hom_τ₂ hS G (-1) 0 1
      (show c.Rel (-1) 0 from rfl) (show c.Rel 0 1 from rfl)
  have hs : eC.hom ≫ EG₀.f = G.map E₀.f ≫ eM₀.inv := by
    have hcomm := eE₀.hom.comm₁₂
    rw [h₁, h₂] at hcomm
    change eC.hom ≫ EG₀.f = G.map E₀.f ≫ eM₀.inv at hcomm
    exact hcomm
  change eC.hom ≫ (EG₀.f ≫ eM₀.hom ≫ G.map lowerDecoder) =
    G.map (E₀.f ≫ lowerDecoder)
  calc
    _ = (eC.hom ≫ EG₀.f) ≫ eM₀.hom ≫ G.map lowerDecoder :=
      (Category.assoc eC.hom EG₀.f (eM₀.hom ≫ G.map lowerDecoder)).symm
    _ = (G.map E₀.f ≫ eM₀.inv) ≫ eM₀.hom ≫ G.map lowerDecoder :=
      congrArg (fun z : G.obj (cokernel δ₀) ⟶ EG₀.X₂ =>
        z ≫ eM₀.hom ≫ G.map lowerDecoder) hs
    _ = G.map E₀.f ≫ (eM₀.inv ≫ eM₀.hom) ≫ G.map lowerDecoder :=
      (Category.assoc (G.map E₀.f) eM₀.inv (eM₀.hom ≫ G.map lowerDecoder)).trans
        (congrArg (fun z : G.obj (M.homology 0) ⟶ G.obj N3 => G.map E₀.f ≫ z)
          (Category.assoc eM₀.inv eM₀.hom (G.map lowerDecoder)).symm)
    _ = G.map E₀.f ≫ 𝟙 (G.obj (M.homology 0)) ≫ G.map lowerDecoder :=
      congrArg (fun z : G.obj (M.homology 0) ⟶ G.obj (M.homology 0) =>
        G.map E₀.f ≫ z ≫ G.map lowerDecoder) eM₀.inv_hom_id
    _ = G.map E₀.f ≫ G.map lowerDecoder :=
      congrArg (fun z : G.obj (M.homology 0) ⟶ G.obj N3 => G.map E₀.f ≫ z)
        (Category.id_comp (G.map lowerDecoder))
    _ = _ := (G.map_comp E₀.f lowerDecoder).symm

private lemma cokernelComparisonValue :
    targetCokernelReader.hom (eC.hom.hom liftedCokernelClass) = ULift.up (1 : ZMod 3) := by
  have h := ConcreteCategory.congr_hom cokernelReaderComparison liftedCokernelClass
  change targetCokernelReader.hom (eC.hom.hom liftedCokernelClass) =
    ULift.up (sourceCokernelReader.hom rawCokernelClass) at h
  exact h.trans (congrArg (ULift.up : ZMod 3 → ULift.{2} (ZMod 3)) sourceCokernelValue)

private abbrev extensionAtMinusOne := hS.homologyExtensionSequence (-2) (-1) 0
  (show c.Rel (-2) (-1) from rfl) (show c.Rel (-1) 0 from rfl)
private def rawKernelClass : (kernel δ₀ : C) := extensionAtMinusOne.g.hom middleClass
private def sourcePReader : P.homology (-1) ⟶ K.X 0 :=
  zeroIncomingDecode P (-1) (P_d (c.prev (-1)) (-1)) ≫ (shiftX (-1)).hom
private def sourceKernelReader : (kernel δ₀ : C) ⟶ K.X 0 := kernel.ι δ₀ ≫ sourcePReader

private lemma sourceKernelValue : sourceKernelReader.hom rawKernelClass = (3 : ZMod 9) := by
  have h : extensionAtMinusOne.g ≫ sourceKernelReader = middleDetect := by
    have he : extensionAtMinusOne.g ≫ kernel.ι δ₀ =
        HomologicalComplex.homologyMap S.g (-1) :=
      hS.homologyExtensionSequence_g_ι (-2) (-1) 0
        (show c.Rel (-2) (-1) from rfl) (show c.Rel (-1) 0 from rfl)
    exact (Category.assoc extensionAtMinusOne.g (kernel.ι δ₀) sourcePReader).symm.trans
      (congrArg (fun z => z ≫ sourcePReader) he)
  have hv := ConcreteCategory.congr_hom h middleClass
  change sourceKernelReader.hom rawKernelClass = middleDetect.hom middleClass at hv
  exact hv.trans middle_value

private abbrev δG₀ := hSG.δ (-1) 0 (show c.Rel (-1) 0 from rfl)
private abbrev eK := connectingKernelMapFunctorIso hS G (-1) 0 (show c.Rel (-1) 0 from rfl)
private abbrev extensionComparisonAtMinusOne := homologyExtensionMapFunctorIso hS G (-2) (-1) 0
  (show c.Rel (-2) (-1) from rfl) (show c.Rel (-1) 0 from rfl)
private abbrev shiftHomologyComparisonAtMinusOne :=
  (HomologicalComplex.mapHomologyFunctorIso (-1) G).app P
private def liftedKernelClass : G.obj (kernel δ₀) := ULift.up rawKernelClass
private def targetKernelReader : (kernel δG₀ : D) ⟶ G.obj (K.X 0) :=
  kernel.ι δG₀ ≫ shiftHomologyComparisonAtMinusOne.hom ≫ G.map sourcePReader

private lemma kernelReaderComparison :
    eK.hom ≫ targetKernelReader = G.map sourceKernelReader := by
  have hs := connectingKernelMapFunctorIso_hom_ι hS G (-1) 0 (show c.Rel (-1) 0 from rfl)
  change eK.hom ≫ kernel.ι δG₀ = G.map (kernel.ι δ₀) ≫ shiftHomologyComparisonAtMinusOne.inv at hs
  change eK.hom ≫ (kernel.ι δG₀ ≫ shiftHomologyComparisonAtMinusOne.hom ≫ G.map sourcePReader) =
    G.map (kernel.ι δ₀ ≫ sourcePReader)
  rw [← Category.assoc, ← Category.assoc, hs]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact (G.map_comp _ _).symm

private lemma kernelComparisonValue :
    targetKernelReader.hom (eK.hom.hom liftedKernelClass) = ULift.up (3 : ZMod 9) := by
  have h := ConcreteCategory.congr_hom kernelReaderComparison liftedKernelClass
  change targetKernelReader.hom (eK.hom.hom liftedKernelClass) =
    ULift.up (sourceKernelReader.hom rawKernelClass) at h
  exact h.trans (congrArg (ULift.up : ZMod 9 → ULift.{2} (ZMod 9)) sourceKernelValue)

example :
    targetCokernelReader.hom (eC.hom.hom liftedCokernelClass) = ULift.up (1 : ZMod 3) ∧
    targetCokernelReader.hom (eE₀.hom.τ₁.hom liftedCokernelClass) = ULift.up (1 : ZMod 3) ∧
    rawCokernelClass ≠ 0 ∧ eC.hom.hom liftedCokernelClass ≠ 0 := by
  refine ⟨cokernelComparisonValue, ?_, ?_, ?_⟩
  · have he : eE₀.hom.τ₁ = eC.hom :=
      homologyExtensionMapFunctorIso_hom_τ₁ hS G (-1) 0 1
        (show c.Rel (-1) 0 from rfl) (show c.Rel 0 1 from rfl)
    exact (congrArg (fun z : G.obj (cokernel δ₀) ⟶ EG₀.X₁ =>
      targetCokernelReader.hom (z.hom liftedCokernelClass)) he).trans cokernelComparisonValue
  · intro hz
    have h := sourceCokernelValue
    rw [hz, map_zero] at h
    exact (by decide : (0 : ZMod 3) ≠ 1) h
  · intro hz
    let r : EG₀.X₁ →ₗ[ℤ] G.obj N3 := targetCokernelReader.hom
    have hc : r (eC.hom.hom liftedCokernelClass) = ULift.up (1 : ZMod 3) :=
      cokernelComparisonValue
    have hzero : r (eC.hom.hom liftedCokernelClass) = 0 :=
      (congrArg r hz).trans r.map_zero
    have hd := congrArg (ULift.down : G.obj N3 → ZMod 3) (hzero.symm.trans hc)
    exact (by decide : (0 : ZMod 3) ≠ 1) hd

example :
    targetKernelReader.hom (eK.hom.hom liftedKernelClass) = ULift.up (3 : ZMod 9) ∧
    targetKernelReader.hom (extensionComparisonAtMinusOne.hom.τ₃.hom liftedKernelClass) =
      ULift.up (3 : ZMod 9) ∧
    rawKernelClass ≠ 0 ∧ eK.hom.hom liftedKernelClass ≠ 0 := by
  refine ⟨kernelComparisonValue, ?_, ?_, ?_⟩
  · rw [homologyExtensionMapFunctorIso_hom_τ₃]
    exact kernelComparisonValue
  · intro hz
    have h := sourceKernelValue
    rw [hz, map_zero] at h
    exact (by decide : (0 : ZMod 9) ≠ 3) h
  · intro hz
    have h := kernelComparisonValue
    rw [hz, map_zero] at h
    have hd := congrArg ULift.down h
    exact (by decide : (0 : ZMod 9) ≠ 3) hd

end HomologyExtensionExactFunctorNaturalityTests
