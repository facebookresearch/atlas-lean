/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonDegreeVanishing
public import MathlibExtTest.Algebra.Homology.HomologySequence.ComparisonKernelFixture
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# An integral extension comparison with a contractible coordinate

The two-term complex `ℤ --3--> ℤ` fits into a short exact sequence with
single complexes in degrees zero and one. Its connecting map is multiplication
by three. Adding the contractible complex `ℤ --1--> ℤ` to the first and
middle complexes gives a comparison with the same right complex.

The left comparison is a homotopy equivalence. The right comparison is the
identity, so the homology five lemma makes the middle comparison a
quasi-isomorphism. Its degree-one map `x ↦ (x,0)` is not an isomorphism.
The homology class of one is constructed from cycles before reduction modulo
three, and the comparison preserves its nonzero coefficient value.
-/

private noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExtTest.HomologySequence.ComparisonKernelFixture

namespace MathlibExtTest.HomologySequence.ComparisonQuasiIsoInteger

abbrev pair : C := ModuleCat.of ℤ (ℤ × ℤ)
abbrev modThree : C := ModuleCat.of ℤ (ZMod 3)

def firstInclusion : integral ⟶ pair := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
def secondInclusion : integral ⟶ pair := ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)
def firstProjection : pair ⟶ integral := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
def secondProjection : pair ⟶ integral := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)

def multiplyThree : integral ⟶ integral :=
  ModuleCat.ofHom ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

def diagonal : pair ⟶ pair :=
  ModuleCat.ofHom (((3 : ℤ) • LinearMap.fst ℤ ℤ ℤ).prod (LinearMap.snd ℤ ℤ ℤ))

@[simp]
theorem first_inclusion_first_projection : firstInclusion ≫ firstProjection = 𝟙 integral := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

@[simp]
theorem second_inclusion_second_projection : secondInclusion ≫ secondProjection = 𝟙 integral := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

@[simp]
theorem second_inclusion_first_projection : secondInclusion ≫ firstProjection = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem pair_decomposition :
    secondProjection ≫ secondInclusion + firstProjection ≫ firstInclusion = 𝟙 pair := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x, y⟩
  simp [firstInclusion, secondInclusion, firstProjection, secondProjection]

theorem pair_homotopy_identity :
    firstProjection ≫ firstInclusion = -secondProjection ≫ secondInclusion + 𝟙 pair := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x, y⟩
  simp [firstInclusion, secondInclusion, firstProjection, secondProjection]

@[simp]
theorem second_inclusion_diagonal : secondInclusion ≫ diagonal = secondInclusion := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  simp [secondInclusion, diagonal]

theorem first_inclusion_diagonal :
    firstInclusion ≫ diagonal = multiplyThree ≫ firstInclusion := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp [firstInclusion, diagonal, multiplyThree, smul_eq_mul]

theorem diagonal_first_projection :
    diagonal ≫ firstProjection = firstProjection ≫ multiplyThree := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x, y⟩
  simp [firstProjection, diagonal, multiplyThree, smul_eq_mul]

abbrev middle := twoTerm multiplyThree
abbrev sourceSequence := sequence multiplyThree

def paddedFirstTerms : ℕ → C
  | 0 => pair
  | 1 => integral
  | _ + 2 => 0

def paddedFirstDifferential : ∀ n, paddedFirstTerms (n + 1) ⟶ paddedFirstTerms n
  | 0 => secondInclusion
  | _ + 1 => 0

def paddedFirst : ChainComplex C ℕ :=
  ChainComplex.of paddedFirstTerms paddedFirstDifferential
    (by intro n; cases n <;> simp [paddedFirstDifferential])

def paddedMiddleTerms : ℕ → C
  | 0 => pair
  | 1 => pair
  | _ + 2 => 0

def paddedMiddleDifferential : ∀ n, paddedMiddleTerms (n + 1) ⟶ paddedMiddleTerms n
  | 0 => diagonal
  | _ + 1 => 0

def paddedMiddle : ChainComplex C ℕ :=
  ChainComplex.of paddedMiddleTerms paddedMiddleDifferential
    (by intro n; cases n <;> simp [paddedMiddleDifferential])

def targetInclusion : paddedFirst ⟶ paddedMiddle :=
  ChainComplex.ofHom (fun n => match n with
    | 0 => 𝟙 pair
    | 1 => secondInclusion
    | _ + 2 => 0) (by
      intro n
      cases n with
      | zero =>
        simpa [paddedFirst, paddedMiddle, paddedFirstDifferential,
          paddedMiddleDifferential] using second_inclusion_diagonal
      | succ n =>
        simp [paddedFirst, paddedMiddle, paddedFirstDifferential,
          paddedMiddleDifferential])

def targetProjection : paddedMiddle ⟶ third :=
  HomologicalComplex.mkHomToSingle (j := 1) firstProjection (fun i hi => by
    obtain rfl : i = 2 := by simpa using hi.symm
    simp [paddedMiddle, paddedMiddleDifferential])

@[simp]
theorem target_projection_one : targetProjection.f 1 = firstProjection := by
  simp [targetProjection, HomologicalComplex.mkHomToSingle_f,
    HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]

def targetSequence : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk targetInclusion targetProjection (by
    apply HomologicalComplex.to_single_hom_ext
    change targetInclusion.f 1 ≫ targetProjection.f 1 = 0
    simp [targetInclusion])

def targetDegreeSplitting (n : ℕ) :
    (targetSequence.map (HomologicalComplex.eval C shape n)).Splitting where
  r := match n with
    | 0 => 𝟙 pair
    | 1 => secondProjection
    | _ + 2 => 0
  s := match n with
    | 0 => 0
    | 1 => firstInclusion
    | _ + 2 => 0
  f_r := by
    rcases n with _ | (_ | n) <;>
      simp [targetSequence, targetInclusion, paddedFirst, paddedFirstTerms,
        paddedMiddle, paddedMiddleTerms]
  s_g := by
    rcases n with _ | (_ | n) <;>
      simp [targetSequence, targetProjection, HomologicalComplex.mkHomToSingle,
        third, HomologicalComplex.single, paddedMiddle, paddedMiddleTerms,
        first_inclusion_first_projection]
  id := by
    rcases n with _ | (_ | n)
    · simp [targetSequence, targetInclusion, targetProjection,
        HomologicalComplex.mkHomToSingle, third, HomologicalComplex.single,
        paddedFirst, paddedFirstTerms, paddedMiddle, paddedMiddleTerms]
    · simpa [targetSequence, targetInclusion, targetProjection,
        HomologicalComplex.mkHomToSingle, third, HomologicalComplex.single,
        paddedFirst, paddedFirstTerms, paddedMiddle, paddedMiddleTerms] using pair_decomposition
    · simp [targetSequence, targetInclusion, targetProjection,
        HomologicalComplex.mkHomToSingle, third, HomologicalComplex.single,
        paddedFirst, paddedFirstTerms, paddedMiddle, paddedMiddleTerms]

theorem target_shortExact : targetSequence.ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n => (targetDegreeSplitting n).shortExact)

def leftComparison : first ⟶ paddedFirst :=
  (ChainComplex.fromSingle₀Equiv paddedFirst integral).symm firstInclusion

def leftProjection : paddedFirst ⟶ first :=
  (ChainComplex.toSingle₀Equiv paddedFirst integral).symm
    ⟨firstProjection, by simp [paddedFirst, paddedFirstDifferential]⟩

@[simp]
theorem left_comparison_zero : leftComparison.f 0 = firstInclusion := by
  simp [leftComparison]

@[simp]
theorem left_projection_zero : leftProjection.f 0 = firstProjection := by
  simp [leftProjection]

@[simp]
theorem left_comparison_succ (n : ℕ) : leftComparison.f (n + 1) = 0 := by
  exact (HomologicalComplex.isZero_single_obj_X shape 0 integral (n + 1) (by simp)).eq_of_src _ _

@[simp]
theorem left_projection_succ (n : ℕ) : leftProjection.f (n + 1) = 0 := by
  exact (HomologicalComplex.isZero_single_obj_X shape 0 integral (n + 1) (by simp)).eq_of_tgt _ _

theorem left_comparison_projection : leftComparison ≫ leftProjection = 𝟙 first := by
  apply HomologicalComplex.from_single_hom_ext
  change leftComparison.f 0 ≫ leftProjection.f 0 = 𝟙 integral
  simp

@[simp]
theorem next_zero : shape.next 0 = 0 :=
  shape.next_eq_self' 0 (by intro k hk; simp [shape, ComplexShape.down_Rel] at hk)

@[simp]
theorem prev_zero : shape.prev 0 = 1 := shape.prev_eq' (show shape.Rel 1 0 from rfl)

@[simp]
theorem next_one : shape.next 1 = 0 := shape.next_eq' (show shape.Rel 1 0 from rfl)

@[simp]
theorem prev_one : shape.prev 1 = 2 := shape.prev_eq' (show shape.Rel 2 1 from rfl)

def leftRetractionHom : ∀ i j, paddedFirst.X i ⟶ paddedFirst.X j
  | 0, 1 => -secondProjection
  | _, _ => 0

def leftRetractionHomotopy : Homotopy (leftProjection ≫ leftComparison) (𝟙 paddedFirst) where
  hom := leftRetractionHom
  zero i j hij := by
    rcases i with _ | i
    · rcases j with _ | (_ | j)
      · rfl
      · exact False.elim (hij rfl)
      · rfl
    · rfl
  comm n := by
    rcases n with _ | (_ | n)
    · simpa [dNext, prevD, leftRetractionHom, paddedFirst, paddedFirstTerms,
        paddedFirstDifferential] using pair_homotopy_identity
    · simp [dNext, prevD, leftRetractionHom, paddedFirst, paddedFirstTerms,
        paddedFirstDifferential]
    · exact (isZero_zero C).eq_of_src _ _

def leftHomotopyEquiv : HomotopyEquiv first paddedFirst where
  hom := leftComparison
  inv := leftProjection
  homotopyHomInvId := Homotopy.ofEq left_comparison_projection
  homotopyInvHomId := leftRetractionHomotopy

theorem left_quasiIso : QuasiIso leftComparison := leftHomotopyEquiv.quasiIso_hom

def middleComparison : middle ⟶ paddedMiddle :=
  ChainComplex.ofHom (fun n => match n with
    | 0 => firstInclusion
    | 1 => firstInclusion
    | _ + 2 => 0) (by
      intro n
      cases n with
      | zero =>
        simpa [middle, twoTerm, differential, paddedMiddle, paddedMiddleDifferential]
          using first_inclusion_diagonal
      | succ n =>
        simp [middle, twoTerm, differential, paddedMiddle, paddedMiddleDifferential])

def middleProjection : paddedMiddle ⟶ middle :=
  ChainComplex.ofHom (fun n => match n with
    | 0 => firstProjection
    | 1 => firstProjection
    | _ + 2 => 0) (by
      intro n
      cases n with
      | zero =>
        simpa [middle, twoTerm, differential, paddedMiddle, paddedMiddleDifferential]
          using diagonal_first_projection.symm
      | succ n =>
        simp [middle, twoTerm, differential, paddedMiddle, paddedMiddleDifferential])

theorem middle_comparison_projection : middleComparison ≫ middleProjection = 𝟙 middle := by
  ext n
  rcases n with _ | (_ | n) <;>
    simp [middleComparison, middleProjection, middle, twoTerm, terms]

def comparison : sourceSequence ⟶ targetSequence :=
  ShortComplex.homMk leftComparison middleComparison (𝟙 third) (by
    apply HomologicalComplex.from_single_hom_ext
    change leftComparison.f 0 ≫ targetInclusion.f 0 =
      (inclusion multiplyThree).f 0 ≫ middleComparison.f 0
    simp [targetInclusion, middleComparison]) (by
    apply HomologicalComplex.to_single_hom_ext
    change middleComparison.f 1 ≫ targetProjection.f 1 =
      (projection multiplyThree).f 1 ≫ (𝟙 third).f 1
    simp [middleComparison])

theorem middle_quasiIso : QuasiIso middleComparison := by
  letI : QuasiIso leftComparison := left_quasiIso
  exact HomologicalComplex.HomologySequence.ComparisonKernel.quasiIso_middle comparison
    (sequence_shortExact multiplyThree) target_shortExact inferInstance inferInstance

theorem first_inclusion_not_epi : ¬ Epi firstInclusion := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective firstInclusion).1 h (0, 1)
  have hy := congrArg Prod.snd hx
  simp [firstInclusion] at hy

theorem middle_one_not_isIso : ¬ IsIso (middleComparison.f 1) := by
  intro h
  letI : IsIso (middleComparison.f 1) := h
  apply first_inclusion_not_epi
  change Epi (middleComparison.f 1)
  infer_instance

def rawCycle : integral ⟶ middle.cycles 0 :=
  middle.liftCycles (𝟙 integral) (shape.next 0) rfl (by
    simp [middle, twoTerm, ChainComplex.of.d])

def rawClass : integral ⟶ middle.homology 0 := rawCycle ≫ middle.homologyπ 0
def unitClass : middle.homology 0 := rawClass (1 : ℤ)

def reductionThree : integral ⟶ modThree :=
  ModuleCat.ofHom
    { toFun := fun x => (x : ZMod 3)
      map_add' := by intro x y; simp
      map_smul' := by intro a x; simp [zsmul_eq_mul, smul_eq_mul] }

theorem multiplyThree_reduction : multiplyThree ≫ reductionThree = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp [multiplyThree, reductionThree, smul_eq_mul, Int.cast_mul]

def homologyReader : middle.homology 0 ⟶ modThree :=
  middle.isoHomologyι₀.hom ≫ middle.descOpcycles reductionThree 1 (by simp)
    (by simpa [middle, twoTerm, differential] using multiplyThree_reduction)

theorem rawClass_reader : rawClass ≫ homologyReader = reductionThree := by
  change rawCycle ≫ middle.homologyπ 0 ≫ middle.homologyι 0 ≫
    middle.descOpcycles reductionThree 1 _ _ = reductionThree
  simp only [Category.assoc, homology_π_ι_assoc, p_descOpcycles,
    rawCycle, liftCycles_i_assoc, Category.id_comp]

theorem unitClass_reader : homologyReader unitClass = 1 := by
  have h := congrArg (fun f : integral ⟶ modThree => f (1 : ℤ)) rawClass_reader
  simpa [unitClass, reductionThree] using h

theorem unitClass_ne_zero : unitClass ≠ 0 := by
  intro h
  have h' := congrArg (fun x => homologyReader x) h
  exact one_ne_zero (by simpa [unitClass_reader] using h')

def targetUnitClass : paddedMiddle.homology 0 := homologyMap middleComparison 0 unitClass
def targetReader : paddedMiddle.homology 0 ⟶ modThree :=
  homologyMap middleProjection 0 ≫ homologyReader

theorem comparison_reader : homologyMap middleComparison 0 ≫ targetReader = homologyReader := by
  rw [targetReader, ← Category.assoc, ← homologyMap_comp,
    middle_comparison_projection, homologyMap_id, Category.id_comp]

theorem targetUnitClass_reader : targetReader targetUnitClass = 1 := by
  have h := congrArg (fun f : middle.homology 0 ⟶ modThree => f unitClass) comparison_reader
  simpa [targetUnitClass, unitClass_reader] using h

theorem targetUnitClass_ne_zero : targetUnitClass ≠ 0 := by
  intro h
  have h' := congrArg (fun x => targetReader x) h
  exact one_ne_zero (by simpa [targetUnitClass_reader] using h')

theorem source_connecting_three :
    thirdClass ≫ (sequence_shortExact multiplyThree).δ 1 0 rfl =
      multiplyThree ≫ firstClass := by
  simpa [thirdClass, thirdCycle, firstClass, firstCycle, sequence,
    HomologicalComplex.comp_liftCycles, HomologicalComplex.comp_liftCycles_assoc] using
    (sequence_shortExact multiplyThree).δ_eq 1 0 rfl
      (𝟙 integral) (by simp) (𝟙 integral) (by simp [sequence])
      multiplyThree (by simp [sequence, twoTerm, differential]) (shape.next 0) rfl

example : QuasiIso comparison.τ₂ := middle_quasiIso

example : ¬ IsIso (middleComparison.f 1) := middle_one_not_isIso

example : homologyReader unitClass = 1 ∧ unitClass ≠ 0 :=
  ⟨unitClass_reader, unitClass_ne_zero⟩

example : targetReader targetUnitClass = 1 ∧ targetUnitClass ≠ 0 :=
  ⟨targetUnitClass_reader, targetUnitClass_ne_zero⟩

example : thirdClass ≫ (sequence_shortExact multiplyThree).δ 1 0 rfl ≫ firstReader =
    multiplyThree := by
  rw [← Category.assoc, source_connecting_three, Category.assoc,
    firstClass_reader, Category.comp_id]

example : IsZero
    (HomologicalComplex.HomologySequence.ComparisonKernel.extraKernel comparison 1) := by
  letI : QuasiIso leftComparison := left_quasiIso
  exact HomologicalComplex.HomologySequence.ComparisonKernel.
    isZero_extraKernel_of_quasiIsoAt_first comparison
      (sequence_shortExact multiplyThree) target_shortExact 1 0 rfl

end MathlibExtTest.HomologySequence.ComparisonQuasiIsoInteger
