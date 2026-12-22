/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# The constant integer multiplication-by-three exact sequence

The literal short exact sequence `ℤ ⟶ ℤ ⟶ ℤ/3`, with maps `×3` and
reduction, supplies a constant inverse-tower row. Native constant cones
give its genuine limit inputs. The integer input `1` projects to `3`
under the first map and to the nonzero residue `1` under the second map.
That residue has the compatible integer lift `1`, so its original Roos
connecting image is zero.

The integer ramp has the nonzero constant Roos boundary `-1`. Its original
lim¹ class is zero, and the last two maps retain the original quotient
projection equations. Multiplication by two on all three terms gives a
map of the actual short exact towers; its residue readout is `2`, and
the original connecting naturality square preserves the zero image.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.SequentialPersistentLayer

namespace SequentialRoosConstantThreeTests

abbrev Integers : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
abbrev Residues : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 3)

def timesThree : Integers ⟶ Integers := AddCommGrpCat.ofHom
  { toFun := fun z => 3 * z
    map_zero' := by simp
    map_add' := by intro x y; ring }

def reduction : Integers ⟶ Residues := AddCommGrpCat.ofHom (Int.castAddHom (ZMod 3))

theorem reduction_one : reduction (1 : ℤ) = (1 : ZMod 3) := by simp [reduction]

def integerRow : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk timesThree reduction (by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    change ((3 * z : ℤ) : ZMod 3) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * z) 3).2 ⟨z, rfl⟩)

theorem integerRow_shortExact : integerRow.ShortExact where
  exact := (ShortComplex.ab_exact_iff integerRow).2 (by
    intro z hz
    change (z : ZMod 3) = 0 at hz
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).1 hz
    exact ⟨a, ha.symm⟩)
  mono_f := (AddCommGrpCat.mono_iff_injective timesThree).2 (by
    intro x y h
    change 3 * x = 3 * y at h
    omega)
  epi_g := (AddCommGrpCat.epi_iff_surjective reduction).2 ZMod.intCast_surjective

local instance : (Functor.const ℕᵒᵖ : AddCommGrpCat.{0} ⥤
    (ℕᵒᵖ ⥤ AddCommGrpCat.{0})).Additive where
  map_add := by
    intro X Y f g
    apply NatTrans.ext
    funext n
    rfl

local instance : PreservesFiniteLimits (Functor.const ℕᵒᵖ : AddCommGrpCat.{0} ⥤
    (ℕᵒᵖ ⥤ AddCommGrpCat.{0})) := by
  letI : PreservesLimitsOfSize.{0, 0} (Functor.const ℕᵒᵖ : AddCommGrpCat.{0} ⥤
      (ℕᵒᵖ ⥤ AddCommGrpCat.{0})) :=
    (colimConstAdj (J := ℕᵒᵖ) (C := AddCommGrpCat.{0})).rightAdjoint_preservesLimits
  infer_instance

local instance : PreservesFiniteColimits (Functor.const ℕᵒᵖ : AddCommGrpCat.{0} ⥤
    (ℕᵒᵖ ⥤ AddCommGrpCat.{0})) := by
  letI : PreservesColimitsOfSize.{0, 0} (Functor.const ℕᵒᵖ : AddCommGrpCat.{0} ⥤
      (ℕᵒᵖ ⥤ AddCommGrpCat.{0})) :=
    (constLimAdj (J := ℕᵒᵖ) (C := AddCommGrpCat.{0})).leftAdjoint_preservesColimits
  infer_instance

def towerRow : ShortComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{0}) :=
  integerRow.map (Functor.const ℕᵒᵖ)

theorem towerRow_shortExact : towerRow.ShortExact :=
  integerRow_shortExact.map_of_exact (Functor.const ℕᵒᵖ)

abbrev six := sixTermSequence towerRow towerRow_shortExact

example : six.Exact := sixTermSequence_exact towerRow towerRow_shortExact
example : Mono (limMap towerRow.f) := sixTermSequence_first_mono towerRow towerRow_shortExact
example : Epi (sequentialLimOneMap towerRow.g) :=
  sixTermSequence_last_epi towerRow towerRow_shortExact

/-- These are native constant-cone lifts into the original chosen limits. -/
def integerLift : Integers ⟶ limit towerRow.X₂ :=
  limit.lift _ (constCone ℕᵒᵖ Integers)

def residueLift : Residues ⟶ limit towerRow.X₃ :=
  limit.lift _ (constCone ℕᵒᵖ Residues)

theorem integerLift_projection (n : ℕ) :
    integerLift ≫ limit.π towerRow.X₂ (op n) = 𝟙 Integers := by
  simp only [integerLift, limit.lift_π, constCone]

theorem residueLift_projection (n : ℕ) :
    residueLift ≫ limit.π towerRow.X₃ (op n) = 𝟙 Residues := by
  simp only [residueLift, limit.lift_π, constCone]

def integerOne : limit towerRow.X₂ := integerLift (1 : ℤ)
def residueOne : limit towerRow.X₃ := residueLift (1 : ZMod 3)

theorem integerOne_projection (n : ℕ) : limit.π towerRow.X₂ (op n) integerOne = (1 : ℤ) := by
  simpa only [integerOne, AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply] using
    ConcreteCategory.congr_hom (integerLift_projection n) (1 : ℤ)

theorem residueOne_projection (n : ℕ) :
    limit.π towerRow.X₃ (op n) residueOne = (1 : ZMod 3) := by
  simpa only [residueOne, AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply] using
    ConcreteCategory.congr_hom (residueLift_projection n) (1 : ZMod 3)

theorem residueOne_ne_zero : residueOne ≠ 0 := by
  intro h
  have hp := residueOne_projection 0
  change (limit.π towerRow.X₃ (op 0)).hom residueOne = 1 at hp
  rw [h, map_zero] at hp
  exact (by decide : (0 : ZMod 3) ≠ 1) hp

theorem firstMap_readout (n : ℕ) :
    limit.π towerRow.X₂ (op n) ((six.map' 0 1) integerOne) = (3 : ℤ) := by
  change (limMap towerRow.f ≫ limit.π towerRow.X₂ (op n)) integerOne = _
  rw [limMap_π]
  change timesThree (limit.π towerRow.X₁ (op n) integerOne) = 3
  rw [integerOne_projection]
  norm_num [timesThree]

/-- The compatible lift starts in the integers and retains the original reduction map. -/
theorem compatibleLift : integerLift ≫ limMap towerRow.g = reduction ≫ residueLift := by
  apply limit.hom_ext
  rintro ⟨n⟩
  rw [Category.assoc, limMap_π, ← Category.assoc, integerLift_projection,
    Category.assoc, residueLift_projection, Category.id_comp, Category.comp_id]

theorem secondMap_one : (six.map' 1 2) integerOne = residueOne := by
  simpa only [integerOne, residueOne, AddCommGrpCat.comp_apply, reduction_one] using
    ConcreteCategory.congr_hom compatibleLift (1 : ℤ)

private theorem second_connecting_zero : limMap towerRow.g ≫
    connecting towerRow towerRow_shortExact = 0 := by
  have h := congrArg (fun a => a ≫ kernel.ι (sequentialLimOneMap towerRow.f))
    (trace_persistentClassMap_zero towerRow towerRow_shortExact)
  simpa only [Category.assoc, persistentClassMap_ι, zero_comp] using h

theorem connecting_one_zero : (six.map' 2 3) residueOne = 0 := by
  rw [← secondMap_one]
  change (limMap towerRow.g ≫ connecting towerRow towerRow_shortExact) integerOne = 0
  rw [second_connecting_zero]

/-- The integer ramp has original coordinates `n` in the same constant tower. -/
def ramp : Integers ⟶ sequentialProduct towerRow.X₁ :=
  Pi.lift (fun n : ℕ => (n : ℕ) • 𝟙 Integers)

theorem ramp_projection (n : ℕ) :
    Pi.π (fun k : ℕ => towerRow.X₁.obj (op k)) n (ramp (1 : ℤ)) = (n : ℤ) := by
  change (ramp ≫ Pi.π (fun k : ℕ => towerRow.X₁.obj (op k)) n) (1 : ℤ) = _
  rw [Pi.lift_π]
  simp [AddCommGrpCat.hom_nsmul, nsmul_eq_mul]

def rawBoundary : sequentialProduct towerRow.X₁ :=
  sequentialDifference towerRow.X₁ (ramp (1 : ℤ))

theorem rawBoundary_projection (n : ℕ) :
    Pi.π (fun k : ℕ => towerRow.X₁.obj (op k)) n rawBoundary = (-1 : ℤ) := by
  change (sequentialDifference towerRow.X₁ ≫
    Pi.π (fun k : ℕ => towerRow.X₁.obj (op k)) n) (ramp (1 : ℤ)) = _
  rw [sequentialDifference_π]
  change Pi.π (fun k : ℕ => towerRow.X₁.obj (op k)) n (ramp 1) -
    Pi.π (fun k : ℕ => towerRow.X₁.obj (op k)) (n + 1) (ramp 1) = -1
  rw [ramp_projection, ramp_projection]
  omega

def boundaryClass : sequentialLimOne towerRow.X₁ := sequentialLimOneπ towerRow.X₁ rawBoundary

theorem boundaryClass_zero : boundaryClass = 0 := by
  simpa only [boundaryClass, rawBoundary, AddCommGrpCat.comp_apply,
    AddCommGrpCat.zero_apply] using ConcreteCategory.congr_hom
      (sequentialDifference_comp_limOneπ towerRow.X₁) (ramp (1 : ℤ))

theorem fourthMap_projection : (six.map' 3 4) boundaryClass =
    sequentialLimOneπ towerRow.X₂ (sequentialProductMap towerRow.f rawBoundary) := by
  exact ConcreteCategory.congr_hom (sequentialLimOneπ_comp_map towerRow.f) rawBoundary

theorem fifthMap_projection : (six.map' 4 5) boundaryClass =
    sequentialLimOneπ towerRow.X₃ (sequentialProductMap towerRow.g rawBoundary) := by
  exact ConcreteCategory.congr_hom (sequentialLimOneπ_comp_map towerRow.g) rawBoundary

example : (six.map' 3 4) boundaryClass = 0 := by
  change (sequentialLimOneMap towerRow.f).hom boundaryClass = 0
  rw [boundaryClass_zero, map_zero]

example : (six.map' 4 5) boundaryClass = 0 := by
  change (sequentialLimOneMap towerRow.g).hom boundaryClass = 0
  rw [boundaryClass_zero, map_zero]

def double (M : AddCommGrpCat.{0}) : M ⟶ M := (2 : ℕ) • 𝟙 M

def integerTwo : integerRow ⟶ integerRow :=
  ShortComplex.homMk (double Integers) (double Integers) (double Residues)
    (by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      change timesThree.hom ((2 : ℕ) • x) = (2 : ℕ) • timesThree.hom x
      exact map_nsmul _ _ _)
    (by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      change reduction.hom ((2 : ℕ) • x) = (2 : ℕ) • reduction.hom x
      exact map_nsmul _ _ _)

def towerTwo : towerRow ⟶ towerRow :=
  (Functor.const ℕᵒᵖ).mapShortComplex.map integerTwo

def sixTwo : six ⟶ six := sixTermSequenceMap towerTwo towerRow_shortExact towerRow_shortExact

theorem coefficientTwo_residue_readout (n : ℕ) :
    limit.π towerRow.X₃ (op n) (sixTwo.app 2 residueOne) = (2 : ZMod 3) := by
  change (limMap towerTwo.τ₃ ≫ limit.π towerRow.X₃ (op n)) residueOne = _
  rw [limMap_π]
  change double Residues (limit.π towerRow.X₃ (op n) residueOne) = 2
  rw [residueOne_projection]
  norm_num [double, AddCommGrpCat.hom_nsmul]

theorem coefficientTwo_residue_ne_zero : sixTwo.app 2 residueOne ≠ 0 := by
  intro h
  have hp := coefficientTwo_residue_readout 0
  change (limit.π towerRow.X₃ (op 0)).hom (sixTwo.app 2 residueOne) = 2 at hp
  rw [h, map_zero] at hp
  exact (by decide : (0 : ZMod 3) ≠ 2) hp

theorem coefficientTwo_connecting_square :
    (six.map' 2 3) (sixTwo.app 2 residueOne) = sixTwo.app 3 ((six.map' 2 3) residueOne) := by
  simpa [six, sixTwo, sixTermSequence, sixTermSequenceMap, AddCommGrpCat.comp_apply] using
    (ConcreteCategory.congr_hom
    (connecting_naturality towerTwo towerRow_shortExact towerRow_shortExact) residueOne).symm

theorem coefficientTwo_connecting_zero : (six.map' 2 3) (sixTwo.app 2 residueOne) = 0 := by
  rw [coefficientTwo_connecting_square, connecting_one_zero]
  exact map_zero _

end SequentialRoosConstantThreeTests
