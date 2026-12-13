/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.ConnesFiniteFunctor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# A nonzero mixed biproduct and its exact Connes sequence

Over ZMod 4 the original mixed B alternates identity and zero. The actual
mixed biproduct constructed from pointwise colimits retains its nonzero
left B image, read independently by its native first projection. The
canonical split mixed sequence remains short exact after finite Connes
totalization.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open CategoryTheory.Preadditive HomologicalComplex

namespace MixedComplexFiniteConnesExactTests

abbrev R := ZMod 4
abbrev V := ModuleCat.of R R

def chain : ChainComplex (ModuleCat R) ℕ where
  X _ := V
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

def M : MixedComplex (ModuleCat R) where
  underlying := chain
  B n := if n % 2 = 0 then 𝟙 V else 0
  B_sq n := by
    by_cases h : n % 2 = 0
    · have h' : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (n + 1) % 2 = 0 := by omega
      simp [h, h']
  B_b_zero := by simp
  anticomm n := by simp

abbrev S := M ⊞ M
def leftZero : S.underlying.X 0 :=
  (biprod.inl : M ⟶ S).underlying.f 0 (1 : V)

def firstOne : S.underlying.X 1 ⟶ V := (biprod.fst : S ⟶ M).underlying.f 1

/-- The actual constructed mixed biproduct retains the original nonzero B
image on the left summand, read by the native first projection. -/
theorem firstOne_B_leftZero : firstOne (S.B 0 leftZero) = 1 := by
  have hi : (biprod.inl : M ⟶ S).underlying.f 1 ≫
      (biprod.fst : S ⟶ M).underlying.f 1 = 𝟙 V := by
    simpa only [MixedComplex.comp_underlying, HomologicalComplex.comp_f,
      MixedComplex.id_underlying, HomologicalComplex.id_f] using
        congrArg (fun f => f.underlying.f 1) (biprod.inl_fst (X := M) (Y := M))
  have h : (biprod.inl : M ⟶ S).underlying.f 0 ≫ S.B 0 ≫ firstOne = M.B 0 := by
    rw [(biprod.inl : M ⟶ S).comm_B_assoc]
    change M.B 0 ≫ (biprod.inl : M ⟶ S).underlying.f 1 ≫
      (biprod.fst : S ⟶ M).underlying.f 1 = M.B 0
    rw [hi, Category.comp_id]
  simpa [firstOne, leftZero, M, ModuleCat.comp_apply] using
    congrArg (fun f => f (1 : V)) h

theorem B_leftZero_nonzero : S.B 0 leftZero ≠ 0 := by
  intro h
  have hx := firstOne_B_leftZero
  rw [h] at hx
  norm_num at hx

def splitSequence : ShortComplex (MixedComplex (ModuleCat R)) :=
  ShortComplex.mk (biprod.inl : M ⟶ S) (biprod.snd : S ⟶ M) biprod.inl_snd

def splitting : splitSequence.Splitting where
  r := biprod.fst
  s := biprod.inr
  f_r := by simpa [splitSequence] using (biprod.inl_fst (X := M) (Y := M))
  s_g := by simpa [splitSequence] using (biprod.inr_snd (X := M) (Y := M))
  id := by simpa [splitSequence] using (biprod.total (X := M) (Y := M))

theorem splitSequence_shortExact : splitSequence.ShortExact := splitting.shortExact

/-- The new finite Connes exactness theorem acts on the actual nonzero
mixed split sequence, without replacing it by a zero fixture. -/
theorem connes_splitSequence_shortExact :
    (splitSequence.map (MixedComplex.connesFiniteTotalFunctor (C := ModuleCat R))).ShortExact :=
  MixedComplex.connesFiniteTotalFunctor_map_shortExact splitSequence splitSequence_shortExact

example : firstOne (S.B 0 leftZero) = 1 := firstOne_B_leftZero
example : S.B 0 leftZero ≠ 0 := B_leftZero_nonzero
example : splitSequence.ShortExact := splitSequence_shortExact
example : (splitSequence.map (MixedComplex.connesFiniteTotalFunctor (C := ModuleCat R))).ShortExact :=
  connes_splitSequence_shortExact

end MixedComplexFiniteConnesExactTests
