/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.DegreewiseSplitConnectingHomotopy
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Distinct integer connecting maps with a common nonzero homology class

The mapping cones of multiplication by two, the row (2,1), and the zero
map form a degreewise split short complex. Its two graded sections are
(0,b) and (-b,b). The native connecting maps read as 1 and -1 on the
original integer generator. Their homotopy is constructed by the
section-choice API, and their common homology class has readout 1 in Z/2.
-/

private noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open CochainComplex.HomComplex

namespace MathlibExtTest.DegreewiseSplitConnectingInteger

abbrev C := ModuleCat.{0} ℤ
abbrev Z : C := ModuleCat.of ℤ ℤ
abbrev W : C := ModuleCat.of ℤ (ZMod 2)
abbrev F : C ⥤ CochainComplex C ℤ := HomologicalComplex.single C (.up ℤ) 0
abbrev X := F.obj Z
abbrev V := F.obj (Z ⊞ Z)
abbrev O := F.obj (0 : C)
def d₂ : X ⟶ X := F.map (𝟙 Z + 𝟙 Z)
def d₂₁ : V ⟶ X := F.map (biprod.desc (𝟙 Z + 𝟙 Z) (𝟙 Z))
def d₀ : X ⟶ O := F.map 0
def ix : X ⟶ V := F.map biprod.inl
def px : V ⟶ X := F.map biprod.snd
def rx : V ⟶ X := F.map biprod.fst
def sx : X ⟶ V := F.map biprod.inr
abbrev A := mappingCone d₂
abbrev E := mappingCone d₂₁
abbrev B := mappingCone d₀

lemma ix_rx : ix ≫ rx = 𝟙 X := by
  simp only [ix, rx, ← Functor.map_comp, biprod.inl_fst, Functor.map_id]
lemma sx_px : sx ≫ px = 𝟙 X := by
  simp only [sx, px, ← Functor.map_comp, biprod.inr_snd, Functor.map_id]
lemma ix_px : ix ≫ px = 0 := by
  simp only [ix, px, ← Functor.map_comp, biprod.inl_snd, Functor.map_zero]
lemma ix_d₂₁ : ix ≫ d₂₁ = d₂ := by
  simp only [ix, d₂₁, d₂, ← Functor.map_comp, biprod.inl_desc]
lemma sx_d₂₁ : sx ≫ d₂₁ = 𝟙 X := by
  simp only [sx, d₂₁, ← Functor.map_comp, biprod.inr_desc, Functor.map_id]
lemma source_total : rx ≫ ix + px ≫ sx = 𝟙 V := by
  simp only [rx, ix, px, sx, ← Functor.map_comp, ← Functor.map_add,
    biprod.total, Functor.map_id]

def i : A ⟶ E := mappingCone.map d₂ d₂₁ ix (𝟙 X) (by rw [comp_id, ix_d₂₁])
def p : E ⟶ B := mappingCone.map d₂₁ d₀ px 0 (by simp [d₀])

@[reassoc]
lemma cone_map_first {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    (a₁ : K₁ ⟶ L₁) (a₂ : K₂ ⟶ L₂) (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂)
    (h : a₁ ≫ g = f ≫ a₂) (n : ℤ) :
    (mappingCone.map a₁ a₂ f g h).f n ≫ (mappingCone.fst a₂).1.v n (n + 1) rfl =
      (mappingCone.fst a₁).1.v n (n + 1) rfl ≫ f.f (n + 1) := by
  rw [mappingCone.map, mappingCone.desc_f _ _ _ _ n (n + 1) rfl]
  simp only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, comp_f, add_comp,
    assoc, mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v, comp_id,
    comp_zero, add_zero]

@[reassoc]
lemma cone_map_second {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    (a₁ : K₁ ⟶ L₁) (a₂ : K₂ ⟶ L₂) (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂)
    (h : a₁ ≫ g = f ≫ a₂) (n : ℤ) :
    (mappingCone.map a₁ a₂ f g h).f n ≫ (mappingCone.snd a₂).v n n (add_zero n) =
      (mappingCone.snd a₁).v n n (add_zero n) ≫ g.f n := by
  rw [mappingCone.map, mappingCone.desc_f _ _ _ _ n (n + 1) rfl]
  simp only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, comp_f, add_comp,
    assoc, mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v, comp_zero,
    comp_id, zero_add]

@[reassoc (attr := simp)]
lemma i_first (n : ℤ) :
    i.f n ≫ (mappingCone.fst d₂₁).1.v n (n + 1) rfl =
      (mappingCone.fst d₂).1.v n (n + 1) rfl ≫ ix.f (n + 1) :=
  cone_map_first _ _ _ _ _ n
@[reassoc (attr := simp)]
lemma i_second (n : ℤ) :
    i.f n ≫ (mappingCone.snd d₂₁).v n n (add_zero n) =
      (mappingCone.snd d₂).v n n (add_zero n) := by
  simpa only [i, id_f, comp_id] using cone_map_second d₂ d₂₁ ix (𝟙 X) _ n
@[reassoc (attr := simp)]
lemma p_first (n : ℤ) :
    p.f n ≫ (mappingCone.fst d₀).1.v n (n + 1) rfl =
      (mappingCone.fst d₂₁).1.v n (n + 1) rfl ≫ px.f (n + 1) :=
  cone_map_first _ _ _ _ _ n
@[reassoc (attr := simp)]
lemma p_second (n : ℤ) :
    p.f n ≫ (mappingCone.snd d₀).v n n (add_zero n) = 0 := by
  simpa only [p, zero_f, comp_zero] using cone_map_second d₂₁ d₀ px 0 _ n

lemma ip_zero : i ≫ p = 0 := by
  ext n
  apply mappingCone.ext_to d₀ n (n + 1) rfl
  · have h := congrArg (fun f : X ⟶ X => f.f (n + 1)) ix_px
    simp only [comp_f, zero_f] at h
    simp only [comp_f, zero_f, assoc, p_first, i_first_assoc, zero_comp]
    rw [h, comp_zero]
  · simp only [comp_f, zero_f, assoc, p_second, comp_zero, zero_comp]

def S : ShortComplex (CochainComplex C ℤ) := ShortComplex.mk i p ip_zero
def r : Cochain E A 0 :=
  mappingCone.liftCochain d₂
    ((mappingCone.fst d₂₁).1.comp (Cochain.ofHom rx) (add_zero 1))
    (mappingCone.snd d₂₁) (zero_add 1)
def s : Cochain B E 0 :=
  mappingCone.liftCochain d₂₁
    ((mappingCone.fst d₀).1.comp (Cochain.ofHom sx) (add_zero 1)) 0 (zero_add 1)
def t : Cochain B A 0 :=
  mappingCone.liftCochain d₂ (mappingCone.fst d₀).1 0 (zero_add 1)

@[reassoc (attr := simp)]
lemma r_first (n : ℤ) :
    r.v n n (add_zero n) ≫ (mappingCone.fst d₂).1.v n (n + 1) rfl =
      (mappingCone.fst d₂₁).1.v n (n + 1) rfl ≫ rx.f (n + 1) := by
  simp only [r, mappingCone.liftCochain_v_fst_v, Cochain.comp_zero_cochain_v,
    Cochain.ofHom_v]
@[reassoc (attr := simp)]
lemma r_second (n : ℤ) :
    r.v n n (add_zero n) ≫ (mappingCone.snd d₂).v n n (add_zero n) =
      (mappingCone.snd d₂₁).v n n (add_zero n) := by
  simp only [r, mappingCone.liftCochain_v_snd_v]
@[reassoc (attr := simp)]
lemma s_first (n : ℤ) :
    s.v n n (add_zero n) ≫ (mappingCone.fst d₂₁).1.v n (n + 1) rfl =
      (mappingCone.fst d₀).1.v n (n + 1) rfl ≫ sx.f (n + 1) := by
  simp only [s, mappingCone.liftCochain_v_fst_v, Cochain.comp_zero_cochain_v,
    Cochain.ofHom_v]
@[reassoc (attr := simp)]
lemma s_second (n : ℤ) :
    s.v n n (add_zero n) ≫ (mappingCone.snd d₂₁).v n n (add_zero n) = 0 := by
  simp only [s, mappingCone.liftCochain_v_snd_v, Cochain.zero_v]
@[reassoc (attr := simp)]
lemma t_first (n : ℤ) :
    t.v n n (add_zero n) ≫ (mappingCone.fst d₂).1.v n (n + 1) rfl =
      (mappingCone.fst d₀).1.v n (n + 1) rfl := by
  simp only [t, mappingCone.liftCochain_v_fst_v]
@[reassoc (attr := simp)]
lemma t_second (n : ℤ) :
    t.v n n (add_zero n) ≫ (mappingCone.snd d₂).v n n (add_zero n) = 0 := by
  simp only [t, mappingCone.liftCochain_v_snd_v, Cochain.zero_v]

lemma zero_second (n : ℤ) : (mappingCone.snd d₀).v n n (add_zero n) = 0 := by
  have h : IsZero (O.X n) :=
    Functor.map_isZero (F ⋙ eval C (.up ℤ) n) (isZero_zero C)
  exact h.eq_of_tgt _ 0

def σ (n : ℤ) : (S.map (eval C (.up ℤ) n)).Splitting where
  r := r.v n n (add_zero n)
  s := s.v n n (add_zero n)
  f_r := by
    change i.f n ≫ r.v n n (add_zero n) = 𝟙 _
    apply mappingCone.ext_to d₂ n (n + 1) rfl
    · have h := congrArg (fun f : X ⟶ X => f.f (n + 1)) ix_rx
      simp only [comp_f, id_f] at h
      simp only [assoc, r_first, i_first_assoc, id_comp]
      rw [h, comp_id]
    · simp only [assoc, r_second, i_second, id_comp]
  s_g := by
    change s.v n n (add_zero n) ≫ p.f n = 𝟙 _
    apply mappingCone.ext_to d₀ n (n + 1) rfl
    · have h := congrArg (fun f : X ⟶ X => f.f (n + 1)) sx_px
      simp only [comp_f, id_f] at h
      simp only [assoc, p_first, s_first_assoc, id_comp]
      rw [h, comp_id]
    · simp only [assoc, p_second, comp_zero, id_comp, zero_second]
  id := by
    change r.v n n (add_zero n) ≫ i.f n + p.f n ≫ s.v n n (add_zero n) = 𝟙 _
    apply mappingCone.ext_to d₂₁ n (n + 1) rfl
    · have h := congrArg (fun f : V ⟶ V => f.f (n + 1)) source_total
      simp only [add_f, comp_f, id_f] at h
      simp only [add_comp, assoc, i_first, r_first_assoc, s_first,
        p_first_assoc, id_comp]
      simpa only [comp_add, assoc, comp_id] using congrArg
        (fun f => (mappingCone.fst d₂₁).1.v n (n + 1) rfl ≫ f) h
    · simp only [add_comp, assoc, i_second, r_second, s_second,
        comp_zero, add_zero, id_comp]

lemma component_zero (n : ℤ) : i.f n ≫ p.f n = 0 := by
  simpa only [comp_f, zero_f] using congrArg (fun f => f.f n) ip_zero

def τ (n : ℤ) : (S.map (eval C (.up ℤ) n)).Splitting where
  r := (σ n).r + p.f n ≫ t.v n n (add_zero n)
  s := (σ n).s - t.v n n (add_zero n) ≫ i.f n
  f_r := by
    change i.f n ≫ ((σ n).r + p.f n ≫ t.v n n (add_zero n)) = 𝟙 _
    rw [comp_add, ← assoc, component_zero, zero_comp, add_zero]
    exact (σ n).f_r
  s_g := by
    change ((σ n).s - t.v n n (add_zero n) ≫ i.f n) ≫ p.f n = 𝟙 _
    rw [sub_comp, assoc, component_zero, comp_zero, sub_zero]
    exact (σ n).s_g
  id := by
    change ((σ n).r + p.f n ≫ t.v n n (add_zero n)) ≫ i.f n +
      p.f n ≫ ((σ n).s - t.v n n (add_zero n) ≫ i.f n) = 𝟙 _
    calc
      _ = (σ n).r ≫ i.f n + p.f n ≫ (σ n).s := by
        simp only [add_comp, comp_sub, assoc]
        abel
      _ = 𝟙 _ := (σ n).id

def positive : B ⟶ A⟦(1 : ℤ)⟧ := homOfDegreewiseSplit S σ
def negative : B ⟶ A⟦(1 : ℤ)⟧ := homOfDegreewiseSplit S τ
def explicitHomotopy : _root_.Homotopy positive negative :=
  connectingMapChoiceHomotopy S σ τ
def unitIn : Z ⟶ B.X (-1) := (mappingCone.inl d₀).v 0 (-1) (by decide)
def componentReadout (f : B ⟶ A⟦(1 : ℤ)⟧) : Z ⟶ Z :=
  unitIn ≫ f.f (-1) ≫ (mappingCone.snd d₂).v 0 0 rfl

lemma τ_second (n : ℤ) :
    (τ n).r ≫ (mappingCone.snd d₂).v n n (add_zero n) =
      (mappingCone.snd d₂₁).v n n (add_zero n) := by
  simp only [τ, add_comp, assoc, t_second, comp_zero, add_zero, σ, r_second]
lemma τ_first (n : ℤ) :
    (τ n).s ≫ (mappingCone.fst d₂₁).1.v n (n + 1) rfl =
      (mappingCone.fst d₀).1.v n (n + 1) rfl ≫
        (sx.f (n + 1) - ix.f (n + 1)) := by
  simp only [τ, sub_comp, assoc, i_first, t_first_assoc, σ, s_first, comp_sub]

lemma positive_readout : componentReadout positive = 𝟙 Z := by
  rw [componentReadout, positive, homOfDegreewiseSplit_f]
  change unitIn ≫ s.v (-1) (-1) rfl ≫ E.d (-1) 0 ≫
    r.v 0 0 rfl ≫ (mappingCone.snd d₂).v 0 0 rfl = _
  rw [r_second, mappingCone.d_snd_v d₂₁ (-1) 0 rfl]
  simp only [X, F, single_obj_d, comp_zero, add_zero, s_first_assoc]
  simp only [unitIn, mappingCone.inl_v_fst_v_assoc, id_comp]
  simpa only [comp_f, id_f] using congrArg (fun f : X ⟶ X => f.f 0) sx_d₂₁

lemma negative_readout : componentReadout negative = -𝟙 Z := by
  rw [componentReadout, negative, homOfDegreewiseSplit_f]
  change unitIn ≫ (τ (-1)).s ≫ E.d (-1) 0 ≫ (τ 0).r ≫
    (mappingCone.snd d₂).v 0 0 rfl = _
  rw [τ_second, mappingCone.d_snd_v d₂₁ (-1) 0 rfl]
  simp only [X, F, single_obj_d, comp_zero, add_zero]
  rw [reassoc_of% (τ_first (-1))]
  simp only [unitIn, assoc, mappingCone.inl_v_fst_v_assoc, id_comp,
    sub_comp]
  have h₁ := congrArg (fun f : X ⟶ X => f.f 0) sx_d₂₁
  have h₂ := congrArg (fun f : X ⟶ X => f.f 0) ix_d₂₁
  simp only [comp_f, id_f] at h₁ h₂
  rw [h₁, h₂]
  change 𝟙 Z - (𝟙 Z + 𝟙 Z) = -𝟙 Z
  abel

lemma gradedSections_ne : (σ (-1)).s ≠ (τ (-1)).s := by
  intro h
  have he : componentReadout positive = componentReadout negative := by
    simp only [componentReadout, positive, negative, homOfDegreewiseSplit_f]
    change unitIn ≫ (σ (-1)).s ≫ E.d (-1) 0 ≫ (σ 0).r ≫
      (mappingCone.snd d₂).v 0 0 rfl =
        unitIn ≫ (τ (-1)).s ≫ E.d (-1) 0 ≫ (τ 0).r ≫
          (mappingCone.snd d₂).v 0 0 rfl
    rw [τ_second, r_second, h]
  have hv := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) he
  rw [positive_readout, negative_readout] at hv
  norm_num at hv

def reduction : Z ⟶ W :=
  ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toIntAlgHom.toLinearMap
abbrev T := F.obj W
def reductionMap : X ⟶ T := F.map reduction
lemma d₂_reduction : d₂ ≫ reductionMap = 0 := by
  have h : (𝟙 Z + 𝟙 Z) ≫ reduction = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (x : ZMod 2) + (x : ZMod 2) = 0
    rw [← two_mul]
    norm_num
  simp only [d₂, reductionMap, ← Functor.map_comp, h, Functor.map_zero]
def decoder : A ⟶ T := mappingCone.desc d₂ 0 reductionMap (by simp [d₂_reduction])
def shiftedDecoder : A⟦(1 : ℤ)⟧ ⟶ T⟦(1 : ℤ)⟧ := decoder⟦(1 : ℤ)⟧'
lemma decoder_zero : decoder.f 0 = (mappingCone.snd d₂).v 0 0 rfl ≫ reduction := by
  rw [decoder, mappingCone.desc_f _ _ _ _ 0 1 rfl]
  simp only [Cochain.zero_v, comp_zero, zero_add]

lemma T_shift_d (a b : ℤ) : (T⟦(1 : ℤ)⟧).d a b = 0 := by
  simp only [shiftFunctor_obj_d', T, F, single_obj_d, smul_zero]
lemma unitIn_cycle : unitIn ≫ B.d (-1) 0 = 0 := by
  rw [unitIn, mappingCone.inl_v_d d₀ 0 (-1) 1 (by decide) (by decide)]
  simp only [d₀, Functor.map_zero, zero_f, zero_comp, X, F,
    single_obj_d, zero_sub, neg_zero]

def unitClass : Z ⟶ B.homology (-1) :=
  B.liftCycles unitIn 0
    ((ComplexShape.up ℤ).next_eq' (by change (-1 : ℤ) + 1 = 0; rfl))
    unitIn_cycle ≫ B.homologyπ (-1)
def moduloTwoReader : (A⟦(1 : ℤ)⟧).homology (-1) ⟶ W :=
  ((A⟦(1 : ℤ)⟧).sc (-1)).descHomology
    ((A⟦(1 : ℤ)⟧).iCycles (-1) ≫ shiftedDecoder.f (-1)) (by
      change (A⟦(1 : ℤ)⟧).toCycles ((ComplexShape.up ℤ).prev (-1)) (-1) ≫
        (A⟦(1 : ℤ)⟧).iCycles (-1) ≫ shiftedDecoder.f (-1) = 0
      rw [← assoc, toCycles_i,
        (shiftedDecoder.comm ((ComplexShape.up ℤ).prev (-1)) (-1)).symm,
        T_shift_d, comp_zero])
lemma reader_projection :
    (A⟦(1 : ℤ)⟧).homologyπ (-1) ≫ moduloTwoReader =
      (A⟦(1 : ℤ)⟧).iCycles (-1) ≫ shiftedDecoder.f (-1) :=
  ((A⟦(1 : ℤ)⟧).sc (-1)).π_descHomology _ _

lemma class_readout (f : B ⟶ A⟦(1 : ℤ)⟧) :
    unitClass ≫ homologyMap f (-1) ≫ moduloTwoReader =
      componentReadout f ≫ reduction := by
  simp only [unitClass, assoc, homologyπ_naturality_assoc,
    reader_projection, cyclesMap_i_assoc, liftCycles_i_assoc]
  change unitIn ≫ f.f (-1) ≫ decoder.f 0 =
    (unitIn ≫ f.f (-1) ≫ (mappingCone.snd d₂).v 0 0 rfl) ≫ reduction
  rw [decoder_zero, assoc, assoc]

def positiveClass : (A⟦(1 : ℤ)⟧).homology (-1) :=
  (unitClass ≫ homologyMap positive (-1)).hom (1 : ℤ)
lemma positiveClass_readout : moduloTwoReader.hom positiveClass = (1 : ZMod 2) := by
  have h := class_readout positive
  rw [positive_readout, id_comp] at h
  exact congrArg (fun f : Z ⟶ W => f.hom 1) h
lemma positiveClass_nonzero : positiveClass ≠ 0 := by
  intro h
  have hr := positiveClass_readout
  rw [h, map_zero] at hr
  exact (by decide : (0 : ZMod 2) ≠ 1) hr

example : (componentReadout positive).hom (1 : ℤ) = 1 := by
  rw [positive_readout]
example : (componentReadout negative).hom (1 : ℤ) = -1 := by
  rw [negative_readout]
example : positive ≠ negative := by
  intro h
  have e := congrArg (fun f => (componentReadout f).hom (1 : ℤ)) h
  rw [positive_readout, negative_readout] at e
  norm_num at e
example : (σ (-1)).s ≠ (τ (-1)).s := gradedSections_ne
example (n : ℤ) : homologyMap positive n = homologyMap negative n :=
  explicitHomotopy.homologyMap_eq n
example : positiveClass ≠ 0 := positiveClass_nonzero
example : moduloTwoReader.hom positiveClass = (1 : ZMod 2) := positiveClass_readout
example :
    (unitClass ≫ homologyMap negative (-1)).hom (1 : ℤ) = positiveClass := by
  rw [← explicitHomotopy.homologyMap_eq (-1)]

end MathlibExtTest.DegreewiseSplitConnectingInteger

