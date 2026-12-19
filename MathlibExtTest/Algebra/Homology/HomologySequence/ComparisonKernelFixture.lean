/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Integral two-term short exact sequences

The complex with differential `d : ℤ → ℤ` in degrees one and zero
sits between the two single complexes. Its connecting map sends the
class of one to the class of `d(1)`. The identity and zero differentials
give different connecting maps on the same integral coefficient objects.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.HomologySequence.ComparisonKernelFixture

abbrev C := ModuleCat.{0} ℤ
abbrev integral : C := ModuleCat.of ℤ ℤ
abbrev shape := ComplexShape.down ℕ
abbrev first : ChainComplex C ℕ := (ChainComplex.single₀ C).obj integral
abbrev third : ChainComplex C ℕ := (HomologicalComplex.single C shape 1).obj integral

def terms : ℕ → C
  | 0 => integral
  | 1 => integral
  | _ + 2 => 0

def differential (d : integral ⟶ integral) : ∀ n, terms (n + 1) ⟶ terms n
  | 0 => d
  | _ + 1 => 0

def twoTerm (d : integral ⟶ integral) : ChainComplex C ℕ :=
  ChainComplex.of terms (differential d) (by intro n; cases n <;> simp [differential])

def inclusion (d : integral ⟶ integral) : first ⟶ twoTerm d :=
  (ChainComplex.fromSingle₀Equiv (twoTerm d) integral).symm (𝟙 integral)

def projection (d : integral ⟶ integral) : twoTerm d ⟶ third :=
  HomologicalComplex.mkHomToSingle (j := 1) (𝟙 integral) (fun i hi => by
    obtain rfl : i = 2 := by simpa using hi.symm
    simp [twoTerm, differential])

@[simp] lemma inclusion_zero (d : integral ⟶ integral) : (inclusion d).f 0 = 𝟙 integral := by
  simp [inclusion]

@[simp] lemma inclusion_succ (d : integral ⟶ integral) (n : ℕ) :
    (inclusion d).f (n + 1) = 0 := by
  simp [inclusion]

@[simp] lemma projection_one (d : integral ⟶ integral) : (projection d).f 1 = 𝟙 integral := by
  simp [projection, HomologicalComplex.mkHomToSingle_f,
    HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]

def sequence (d : integral ⟶ integral) : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk (inclusion d) (projection d) (by
    apply HomologicalComplex.to_single_hom_ext
    change (inclusion d).f 1 ≫ (projection d).f 1 = 0
    simp)

def degreeSplitting (d : integral ⟶ integral) (n : ℕ) :
    ((sequence d).map (HomologicalComplex.eval C shape n)).Splitting where
  r := match n with
    | 0 => 𝟙 integral
    | _ + 1 => 0
  s := match n with
    | 0 => 0
    | 1 => 𝟙 integral
    | _ + 2 => 0
  f_r := by
    rcases n with _ | (_ | n) <;>
      simp [sequence, inclusion, first, third, HomologicalComplex.single, terms]
  s_g := by
    rcases n with _ | (_ | n) <;>
      simp [sequence, projection, HomologicalComplex.mkHomToSingle, first, third,
        HomologicalComplex.single, terms]
  id := by
    rcases n with _ | (_ | n) <;>
      simp [sequence, inclusion, projection, HomologicalComplex.mkHomToSingle,
        first, third, HomologicalComplex.single, twoTerm, terms]

theorem sequence_shortExact (d : integral ⟶ integral) : (sequence d).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n => (degreeSplitting d n).shortExact)

def firstCycle : integral ⟶ first.cycles 0 :=
  first.liftCycles (𝟙 integral) (shape.next 0) rfl (by simp)

def thirdCycle : integral ⟶ third.cycles 1 :=
  third.liftCycles (𝟙 integral) 0 (shape.next_eq' (show shape.Rel 1 0 from rfl)) (by simp)

def firstClass : integral ⟶ first.homology 0 := firstCycle ≫ first.homologyπ 0
def thirdClass : integral ⟶ third.homology 1 := thirdCycle ≫ third.homologyπ 1

def firstReader : first.homology 0 ⟶ integral :=
  (HomologicalComplex.singleObjHomologySelfIso shape 0 integral).hom

theorem firstClass_reader : firstClass ≫ firstReader = 𝟙 integral := by
  simp [firstClass, firstReader, firstCycle,
    HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
    HomologicalComplex.singleObjCyclesSelfIso_hom,
    HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]

theorem source_connecting :
    thirdClass ≫ (sequence_shortExact (𝟙 integral)).δ 1 0 rfl = firstClass := by
  simpa [thirdClass, thirdCycle, firstClass, firstCycle, sequence] using
    (sequence_shortExact (𝟙 integral)).δ_eq 1 0 rfl
      (𝟙 integral) (by simp) (𝟙 integral) (by simp [sequence])
      (𝟙 integral) (by simp [sequence, twoTerm, differential]) (shape.next 0) rfl

theorem target_connecting :
    thirdClass ≫ (sequence_shortExact 0).δ 1 0 rfl = 0 := by
  simpa [thirdClass, thirdCycle, sequence] using
    (sequence_shortExact 0).δ_eq 1 0 rfl
      (𝟙 integral) (by simp) (𝟙 integral) (by simp [sequence])
      (0 : integral ⟶ integral) (by simp [sequence, twoTerm, differential])
      (shape.next 0) rfl

end MathlibExtTest.HomologySequence.ComparisonKernelFixture
