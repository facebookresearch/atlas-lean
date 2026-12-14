/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.PrimitiveExtensionObstruction
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# A prescribed primitive which does not extend

All complexes are complexes of integer modules. The middle differential is the
actual reduction ZMod4 → ZMod2. The left complex has ZMod2 in degrees0,1 and zero
differential; its inclusion is multiplication by2 in degree0 and identity in degree1.
The quotient has ZMod2 in degree0 and zero in degree1.

For the zero prescribed cycle, quotient primitive1 has obstruction class1 in the
left H¹ and cannot extend to a middle cycle. Primitive0 does extend. Both conclusions
use the same original maps and the general obstruction, without a supplied value
isomorphism or an assumed connecting-map computation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.PrimitiveExtension

namespace PrimitiveExtensionZModFourTests

abbrev R₂ : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2)
abbrev R₄ : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 4)

def reduction : R₄ ⟶ R₂ := ModuleCat.ofHom {
  toFun := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)
  map_add' := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).map_add
  map_smul' := fun k x => map_zsmul _ x k }

private def doubleCast : ℤ →+ ZMod 4 := 2 • Int.castAddHom (ZMod 4)

private def doubleAdd : ZMod 2 →+ ZMod 4 :=
  ZMod.lift 2 ⟨doubleCast, by norm_num [doubleCast]⟩

def inclusion : R₂ ⟶ R₄ := ModuleCat.ofHom {
  toFun := doubleAdd
  map_add' := doubleAdd.map_add
  map_smul' := fun k x => map_zsmul doubleAdd x k }

@[simp] theorem reduction_one : reduction (1 : ZMod 4) = 1 := by
  simp [reduction]

@[simp] theorem reduction_two : reduction (2 : ZMod 4) = 0 := by
  norm_num [reduction]

@[simp] theorem inclusion_one : inclusion (1 : ZMod 2) = 2 := by
  change ZMod.lift 2 _ (1 : ZMod 2) = (2 : ZMod 4)
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by norm_num, ZMod.lift_coe]
  norm_num [doubleCast]

theorem inclusion_reduction : inclusion ≫ reduction = 0 := by
  ext x
  fin_cases x <;> simp

theorem inclusion_injective : Function.Injective inclusion := by
  intro x y h
  fin_cases x <;> fin_cases y <;> norm_num at h ⊢

theorem reduction_surjective : Function.Surjective reduction := by
  intro x
  fin_cases x
  · exact ⟨0, by simp⟩
  · exact ⟨1, reduction_one⟩

theorem original_row_exact : Function.Exact inclusion reduction := by
  intro x
  fin_cases x
  · constructor
    · intro _; exact ⟨0, by simp⟩
    · intro _; simp
  · constructor
    · intro h; norm_num at h
    · rintro ⟨y, hy⟩; fin_cases y <;> norm_num at hy
  · constructor
    · intro _; exact ⟨1, inclusion_one⟩
    · intro _; exact reduction_two
  · constructor
    · intro h; norm_num [reduction] at h
    · rintro ⟨y, hy⟩; fin_cases y <;> norm_num at hy

private def terms (A B : ModuleCat ℤ) (i : ℤ) : ModuleCat ℤ :=
  if i = 0 then A else if i = 1 then B else 0

private def step {A B : ModuleCat ℤ} (f : A ⟶ B) (i : ℤ) :
    terms A B i ⟶ terms A B (i + 1) :=
  if hi : i = 0 then
    eqToHom (by simp [terms, hi]) ≫ f ≫ eqToHom (by simp [terms, hi])
  else 0

private def twoTerm {A B : ModuleCat ℤ} (f : A ⟶ B) :
    CochainComplex (ModuleCat ℤ) ℤ :=
  CochainComplex.of (terms A B) (step f) (by
    intro i
    by_cases hi : i = 0
    · subst i; simp [step]
    · simp [step, hi])

private theorem twoTerm_d {A B : ModuleCat ℤ} (f : A ⟶ B) :
    (twoTerm f).d 0 1 = f := by simp [twoTerm, CochainComplex.of_d, step]

private theorem twoTerm_d_one {A B : ModuleCat ℤ} (f : A ⟶ B) :
    (twoTerm f).d 1 2 = 0 := by simp [twoTerm, CochainComplex.of_d, step]

private def component {A B A' B' : ModuleCat ℤ} (a : A ⟶ A') (b : B ⟶ B')
    (i : ℤ) : terms A B i ⟶ terms A' B' i :=
  if hi : i = 0 then eqToHom (by simp [terms, hi]) ≫ a ≫ eqToHom (by simp [terms, hi])
  else if hi : i = 1 then eqToHom (by simp [terms, hi]) ≫ b ≫ eqToHom (by simp [terms, hi])
  else 0

private def twoTermMap {A B A' B' : ModuleCat ℤ} {f : A ⟶ B} {f' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (h : f ≫ b = a ≫ f') : twoTerm f ⟶ twoTerm f' :=
  CochainComplex.ofHom (component a b) (by
    intro i
    by_cases hi : i = 0
    · subst i
      simpa [twoTerm, CochainComplex.of_d, component, step] using h.symm
    · simp [twoTerm, CochainComplex.of_d, step, hi])

def L : CochainComplex (ModuleCat ℤ) ℤ := twoTerm (0 : R₂ ⟶ R₂)
def M : CochainComplex (ModuleCat ℤ) ℤ := twoTerm reduction
def N : CochainComplex (ModuleCat ℤ) ℤ := twoTerm (0 : R₂ ⟶ 0)

def i : L ⟶ M := twoTermMap inclusion (𝟙 _) (by
  simpa only [zero_comp] using inclusion_reduction.symm)

def g : M ⟶ N := twoTermMap reduction (0 : R₂ ⟶ 0) (by simp)

@[simp] theorem i_zero : i.f 0 = inclusion := by simp [i, twoTermMap, component]
@[simp] theorem i_one : i.f 1 = 𝟙 R₂ := by simp [i, twoTermMap, component]
@[simp] theorem g_zero : g.f 0 = reduction := by simp [g, twoTermMap, component]
@[simp] theorem g_one : g.f 1 = 0 := by simp [g, twoTermMap, component]
@[simp] theorem M_d : M.d 0 1 = reduction := twoTerm_d reduction
@[simp] theorem L_d : L.d 0 1 = 0 := twoTerm_d (0 : R₂ ⟶ R₂)
@[simp] theorem N_d : N.d 0 1 = 0 := twoTerm_d (0 : R₂ ⟶ 0)
@[simp] theorem L_d_one : L.d 1 2 = 0 := twoTerm_d_one (0 : R₂ ⟶ R₂)

theorem i_g : i ≫ g = 0 := by
  ext n
  by_cases h₀ : n = 0
  · subst n; simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
      i_zero, g_zero] using inclusion_reduction
  · by_cases h₁ : n = 1
    · subst n; simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
        i_one, g_one, comp_zero]
    · simp [HomologicalComplex.comp_f, i, g, twoTermMap, component, h₀, h₁]

def S : ShortComplex (CochainComplex (ModuleCat ℤ) ℤ) := ShortComplex.mk i g i_g

theorem S_shortExact : S.ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  by_cases h₀ : n = 0
  · subst n
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · change (ShortComplex.mk inclusion reduction inclusion_reduction).Exact
      apply (ShortComplex.moduleCat_exact_iff _).mpr
      intro x hx
      exact (original_row_exact x).1 hx
    · exact ConcreteCategory.mono_of_injective _ inclusion_injective
    · exact ConcreteCategory.epi_of_surjective _ reduction_surjective
  · by_cases h₁ : n = 1
    · subst n
      refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
      · apply (ShortComplex.moduleCat_exact_iff _).mpr
        intro x _
        exact ⟨x, by simp [S, i_one]⟩
      · change Mono (𝟙 R₂); infer_instance
      · change Epi (0 : R₂ ⟶ (0 : ModuleCat ℤ)); infer_instance
    · have hz : IsZero ((S.map (HomologicalComplex.eval (ModuleCat ℤ) (.up ℤ) n)).X₂) := by
        change IsZero (terms R₄ R₂ n)
        simp only [terms, if_neg h₀, if_neg h₁]
        infer_instance
      refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ hz) ?_ ?_
      · change Mono ((component inclusion (𝟙 R₂)) n)
        simp only [component, dif_neg h₀, dif_neg h₁, terms, if_neg h₀, if_neg h₁]
        infer_instance
      · change Epi ((component reduction (0 : R₂ ⟶ 0)) n)
        simp only [component, dif_neg h₀, dif_neg h₁, terms, if_neg h₀, if_neg h₁]
        infer_instance

def prescribed : R₂ ⟶ M.cycles 1 := 0

def quotientOne : R₂ ⟶ primitiveObject N 0 (prescribed ≫ cyclesMap g 1) :=
  pullback.lift (𝟙 R₂) 0 (by
    apply (cancel_mono (N.iCycles 1)).1
    simp only [Category.assoc, toCycles_i, Category.id_comp, N_d,
      comp_zero, zero_comp])

def middleZero : R₂ ⟶ primitiveObject M 0 prescribed :=
  pullback.lift 0 0 (by simp)

def quotientZero : R₂ ⟶ primitiveObject N 0 (prescribed ≫ cyclesMap g 1) :=
  middleZero ≫ transition g 0 prescribed

@[simp] theorem quotientOne_vector : quotientOne ≫ primitiveVector N 0
    (prescribed ≫ cyclesMap g 1) = 𝟙 R₂ := pullback.lift_fst _ _ _

@[simp] theorem quotientOne_base : quotientOne ≫ primitiveBase N 0
    (prescribed ≫ cyclesMap g 1) = 0 := pullback.lift_snd _ _ _

theorem original_primitive_one_read :
    (quotientOne ≫ primitiveVector N 0 (prescribed ≫ cyclesMap g 1))
      (1 : ZMod 2) = 1 :=
  congrArg (fun f : R₂ ⟶ R₂ => f (1 : ZMod 2)) quotientOne_vector

theorem original_primitive_one_nonzero : quotientOne ≠ 0 := by
  intro h
  have h₁ := original_primitive_one_read
  rw [h, zero_comp] at h₁
  norm_num at h₁

def leftCycle : R₂ ⟶ L.cycles 1 := L.liftCycles (𝟙 R₂) 2
  ((ComplexShape.up ℤ).next_eq' (by rfl)) (by simp only [Category.id_comp, L_d_one])

@[simp] theorem leftCycle_i : leftCycle ≫ L.iCycles 1 = 𝟙 R₂ := liftCycles_i _ _ _ _ _

def leftHomologyReader : L.homology 1 ⟶ R₂ :=
  (L.isoHomologyπ 0 1 ((ComplexShape.up ℤ).prev_eq' (by rfl)) L_d).inv ≫ L.iCycles 1

@[simp] theorem leftClass_read : leftCycle ≫ L.homologyπ 1 ≫ leftHomologyReader =
    𝟙 R₂ := by
  calc
    _ = leftCycle ≫ (L.homologyπ 1 ≫
        (L.isoHomologyπ 0 1 ((ComplexShape.up ℤ).prev_eq' (by rfl)) L_d).inv) ≫
        L.iCycles 1 := by simp only [leftHomologyReader, Category.assoc]
    _ = leftCycle ≫ L.iCycles 1 := by
      rw [HomologicalComplex.isoHomologyπ_hom_inv_id, Category.comp_id]
    _ = _ := leftCycle_i

theorem quotientOne_obstruction :
    quotientOne ≫ obstruction S S_shortExact 0 prescribed = leftCycle ≫ L.homologyπ 1 := by
  haveI : Epi reduction := ConcreteCategory.epi_of_surjective _ reduction_surjective
  apply (cancel_epi reduction).1
  have h := obstruction_readout S S_shortExact 0 prescribed
    (reduction ≫ quotientOne) (𝟙 R₄) (reduction ≫ leftCycle) (by
      simp only [S, Category.id_comp, g_zero, Category.assoc, quotientOne_vector,
        Category.comp_id]) (by
      apply (cancel_mono (M.iCycles 1)).1
      simp only [S, Category.assoc, cyclesMap_i, leftCycle_i, Category.comp_id,
        i_one, Category.id_comp, Preadditive.sub_comp, toCycles_i, M_d,
        prescribed, quotientOne_base, zero_comp, comp_zero, sub_zero])
  simpa only [Category.assoc] using h

theorem prescribed_one_read :
    (quotientOne ≫ obstruction S S_shortExact 0 prescribed ≫ leftHomologyReader)
      (1 : ZMod 2) = 1 := by
  have h : quotientOne ≫ obstruction S S_shortExact 0 prescribed ≫ leftHomologyReader =
      𝟙 R₂ := by
    rw [← Category.assoc, quotientOne_obstruction, Category.assoc, leftClass_read]
  exact congrArg (fun f : R₂ ⟶ R₂ => f (1 : ZMod 2)) h

theorem prescribed_one_obstruction_nonzero :
    quotientOne ≫ obstruction S S_shortExact 0 prescribed ≠ 0 := by
  intro h
  have h₁ := prescribed_one_read
  rw [← Category.assoc, h, zero_comp] at h₁
  norm_num at h₁

theorem prescribed_one_not_liftable :
    ¬ ∃ (W : ModuleCat ℤ) (e : W ⟶ R₂) (_ : Epi e)
      (v : W ⟶ primitiveObject M 0 prescribed),
      e ≫ quotientOne = v ≫ transition g 0 prescribed := by
  exact fun h => prescribed_one_obstruction_nonzero
    ((obstruction_eq_zero_iff_lift_after_epi S S_shortExact 0 prescribed quotientOne).2 h)

theorem prescribed_zero_lifts : middleZero ≫ transition g 0 prescribed = quotientZero := rfl

theorem prescribed_zero_obstruction :
    quotientZero ≫ obstruction S S_shortExact 0 prescribed = 0 := by
  rw [quotientZero, Category.assoc, transition_obstruction, comp_zero]

theorem primitive_transition_not_epi : ¬ Epi (transition g 0 prescribed) := by
  intro h
  have hz := (transition_epi_iff_obstruction_zero S S_shortExact 0 prescribed).1 h
  apply prescribed_one_obstruction_nonzero
  rw [hz, comp_zero]

end PrimitiveExtensionZModFourTests
