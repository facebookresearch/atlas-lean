/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.HomologyEpicCoverage
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public meta import Mathlib.Tactic

/-!
# Sharp homology coverage for a nonflat integer-module complex

The original short complex has terms M, M × M, M for M = ZMod 6 as
an integer module, with f(a) = (2a,0) and g(x,y) = 2y. Its cycles and
boundaries define the original homology classes represented by (1,0)
and (0,3). Reduction of both coordinates modulo2 earns a homology
isomorphism with (ZMod2)².

Multiplication by3 on every term induces the identity on homology.
The joint cycle/boundary cover is epic, although the cycle map is not
epic and the opcycle map is not monic. Multiplication by2 sends every
cycle into an original boundary and kills the nonzero homology classes.
No homology model or comparison equation is supplied as a hypothesis.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.HomologyCoverageZModSix

abbrev R := ZMod 6
abbrev C := ModuleCat.{0} ℤ
abbrev M : C := ModuleCat.of ℤ R
abbrev P : C := ModuleCat.of ℤ (R × R)
abbrev Z : C := ModuleCat.of ℤ ℤ
abbrev B : C := ModuleCat.of ℤ (ZMod 2 × ZMod 2)

def two : M ⟶ M := (2 : ℕ) • 𝟙 M

theorem two_apply (a : R) : two a = (2 : R) * a := by
  change (2 : ℕ) • a = _
  simp only [nsmul_eq_mul]

def f : M ⟶ P :=
  ModuleCat.ofHom (two.hom.prod (0 : R →ₗ[ℤ] R))

def g : P ⟶ M :=
  ModuleCat.ofHom (two.hom.comp (LinearMap.snd ℤ R R))

theorem f_apply (a : R) : f a = ((2 : R) * a, 0) := by
  change (two a, 0) = _
  rw [two_apply]

theorem g_apply (v : R × R) : g v = (2 : R) * v.2 := by
  change two v.2 = _
  rw [two_apply]

def S : ShortComplex C := ShortComplex.mk f g (by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change g (f a) = 0
  rw [f_apply, g_apply]
  simp)

theorem coefficient_not_flat : ¬ Module.Flat ℤ R := by
  intro h
  letI := h
  have hr : IsSMulRegular R (6 : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular (.of_ne_zero (by decide : (6 : ℤ) ≠ 0))
  exact (by decide : (1 : R) ≠ 0) (hr (by norm_num))

/-- These maps multiply every original term by the same natural scalar. -/
def scalarMap (n : ℕ) : S ⟶ S where
  τ₁ := n • 𝟙 M
  τ₂ := n • 𝟙 P
  τ₃ := n • 𝟙 M
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change f.hom (n • a) = n • f.hom a
    simp only [map_nsmul]
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change g.hom (n • v) = n • g.hom v
    simp only [map_nsmul]

theorem scalarMap_middle_apply (n : ℕ) (v : R × R) :
    (scalarMap n).τ₂ v = n • v := by
  change (n • (LinearMap.id : (R × R) →ₗ[ℤ] (R × R))) v = _
  rw [LinearMap.smul_apply, LinearMap.id_apply]

def vectorMap (v : R × R) : Z ⟶ P :=
  ModuleCat.ofHom
    { toFun := fun n : ℤ => n • v
      map_add' := fun a b => add_smul a b v
      map_smul' := fun a b => mul_smul a b v }

/-- A native cycle is lifted from its original vector, not from homology data. -/
def cycle (v : R × R) (hv : g v = 0) : S.cycles :=
  S.liftCycles (vectorMap v) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro n
    change g.hom (n • v) = 0
    rw [map_smul, hv, smul_zero]) (1 : ℤ)

def cycleValue (z : S.cycles) : R × R := S.iCycles z

theorem cycle_value (v : R × R) (hv : g v = 0) :
    cycleValue (cycle v hv) = v := by
  unfold cycleValue cycle
  change (S.liftCycles _ _ ≫ S.iCycles) (1 : ℤ) = v
  rw [S.liftCycles_i]
  change (1 : ℤ) • v = v
  exact one_smul ℤ v

theorem cycle_condition (z : S.cycles) : (2 : R) * (cycleValue z).2 = 0 := by
  have h := congrArg (fun a : S.cycles ⟶ M => a z) S.iCycles_g
  change g (cycleValue z) = 0 at h
  rw [g_apply] at h
  exact h

theorem cycleValue_boundary (a : R) : cycleValue (S.toCycles a) = f a :=
  congrArg (fun h : M ⟶ P => h a) S.toCycles_i

theorem cycleValue_scalar (n : ℕ) (z : S.cycles) :
    cycleValue (cyclesMap (scalarMap n) z) = n • cycleValue z := by
  have h := congrArg (fun a : S.cycles ⟶ P => a z) (cyclesMap_i (scalarMap n))
  change cycleValue (cyclesMap (scalarMap n) z) =
    (scalarMap n).τ₂ (cycleValue z) at h
  rw [scalarMap_middle_apply] at h
  exact h

def modTwo : R →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)).toAddMonoidHom.toIntLinearMap

theorem modTwo_one : modTwo 1 = 1 := by
  change (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)) 1 = 1
  exact map_one _

theorem modTwo_three : modTwo 3 = 1 := by
  change (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)) 3 = 1
  norm_num

theorem modTwo_two_mul (a : R) : modTwo ((2 : R) * a) = 0 := by
  change (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)) (2 * a) = 0
  rw [map_mul]
  norm_num

def reduce : P ⟶ B :=
  ModuleCat.ofHom ((modTwo.comp (LinearMap.fst ℤ R R)).prod
    (modTwo.comp (LinearMap.snd ℤ R R)))

theorem reduce_apply (v : R × R) : reduce v = (modTwo v.1, modTwo v.2) := rfl

def cycleReader : S.cycles ⟶ B := S.iCycles ≫ reduce

theorem cycleReader_boundary : S.toCycles ≫ cycleReader = 0 := by
  change S.toCycles ≫ (S.iCycles ≫ reduce) = 0
  rw [← Category.assoc, S.toCycles_i]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change reduce (f a) = 0
  rw [f_apply, reduce_apply, modTwo_two_mul, map_zero]

/-- The reader descends through the actual homology cokernel. -/
def homologyReader : S.homology ⟶ B :=
  S.descHomology cycleReader cycleReader_boundary

def classOf (v : R × R) (hv : g v = 0) : S.homology :=
  S.homologyπ (cycle v hv)

theorem classOf_read (v : R × R) (hv : g v = 0) :
    homologyReader (classOf v hv) = reduce v := by
  have h := congrArg (fun a : S.cycles ⟶ B => a (cycle v hv))
    (S.π_descHomology cycleReader cycleReader_boundary)
  change homologyReader (classOf v hv) = reduce (cycleValue (cycle v hv)) at h
  rw [cycle_value] at h
  exact h

def classA : S.homology := classOf (1, 0) (by rw [g_apply]; simp)
def classB : S.homology := classOf (0, 3) (by rw [g_apply]; norm_num)

theorem classA_read : homologyReader classA = (1, 0) := by
  rw [classA, classOf_read, reduce_apply, modTwo_one, map_zero]

theorem classB_read : homologyReader classB = (0, 1) := by
  rw [classB, classOf_read, reduce_apply, map_zero, modTwo_three]

theorem classA_ne_zero : classA ≠ 0 := by
  intro h
  have e := classA_read
  rw [h, map_zero] at e
  exact (by decide : (0 : ZMod 2 × ZMod 2) ≠ (1, 0)) e

theorem classB_ne_zero : classB ≠ 0 := by
  intro h
  have e := classB_read
  rw [h, map_zero] at e
  exact (by decide : (0 : ZMod 2 × ZMod 2) ≠ (0, 1)) e

theorem homologyReader_eq_zero (x : S.homology) (hx : homologyReader x = 0) : x = 0 := by
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance x
  have h := congrArg (fun a : S.cycles ⟶ B => a z)
    (S.π_descHomology cycleReader cycleReader_boundary)
  change homologyReader (S.homologyπ z) = reduce (cycleValue z) at h
  rw [hz, hx] at h
  have hred : (modTwo (cycleValue z).1, modTwo (cycleValue z).2) = (0, 0) := by
    simpa only [reduce_apply] using h.symm
  obtain ⟨a, ha⟩ := (by decide :
    ∀ v : R × R, (2 : R) * v.2 = 0 →
      (modTwo v.1, modTwo v.2) = (0, 0) → ∃ a : R, ((2 : R) * a, 0) = v)
    (cycleValue z) (cycle_condition z) hred
  have hb : z = S.toCycles a := by
    apply (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
    change cycleValue z = cycleValue (S.toCycles a)
    rw [cycleValue_boundary, f_apply]
    exact ha.symm
  rw [← hz, hb]
  change (S.toCycles ≫ S.homologyπ) a = 0
  rw [S.toCycles_comp_homologyπ]

theorem homologyReader_mono : Mono homologyReader := by
  apply (ModuleCat.mono_iff_injective homologyReader).mpr
  intro x y h
  apply sub_eq_zero.mp
  apply homologyReader_eq_zero
  rw [map_sub, h, sub_self]

theorem homologyReader_epi : Epi homologyReader := by
  apply (ModuleCat.epi_iff_surjective homologyReader).mpr
  intro w
  obtain ⟨v, hv, hr⟩ := (by decide :
    ∀ w : ZMod 2 × ZMod 2, ∃ v : R × R,
      (2 : R) * v.2 = 0 ∧ (modTwo v.1, modTwo v.2) = w) w
  refine ⟨classOf v (by rw [g_apply]; exact hv), ?_⟩
  rw [classOf_read, reduce_apply]
  exact hr

theorem homologyReader_isIso : IsIso homologyReader := by
  letI := homologyReader_mono
  letI := homologyReader_epi
  exact isIso_of_mono_of_epi homologyReader

/-- The homology model is earned from the original cycle and boundary readers. -/
def homologyIso : S.homology ≅ B := by
  letI := homologyReader_isIso
  exact asIso homologyReader

/-- Scalar3 has a direct joint-coverage witness, despite missing target cycles. -/
theorem scalar_three_cycle_boundary (z : S.cycles) :
    cyclesMap (scalarMap 3) z + S.toCycles ((2 : R) * (cycleValue z).1) = z := by
  apply (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
  rw [map_add]
  change cycleValue (cyclesMap (scalarMap 3) z) +
    cycleValue (S.toCycles ((2 : R) * (cycleValue z).1)) = cycleValue z
  rw [cycleValue_scalar, cycleValue_boundary, f_apply]
  simp only [Prod.smul_def, nsmul_eq_mul, Prod.mk_add_mk, add_zero]
  exact (by decide : ∀ v : R × R, (2 : R) * v.2 = 0 →
    ((3 : R) * v.1 + 2 * (2 * v.1), (3 : R) * v.2) = v)
    (cycleValue z) (cycle_condition z)

/-- This uses the frozen module lifting criterion on original cycles/boundaries. -/
theorem scalar_three_homology_epi : Epi (homologyMap (scalarMap 3)) :=
  (epi_homologyMap_iff_cycle_boundary_lifts (scalarMap 3)).mpr
    (fun z => ⟨z, (2 : R) * (cycleValue z).1, scalar_three_cycle_boundary z⟩)

theorem scalar_three_joint_cover_epi :
    Epi (homologyCycleBoundaryCover (scalarMap 3)) :=
  (epi_homologyMap_iff_epi_cycleBoundaryCover (scalarMap 3)).mp scalar_three_homology_epi

theorem scalar_three_homology_id : homologyMap (scalarMap 3) = 𝟙 S.homology := by
  apply (cancel_epi S.homologyπ).1
  rw [homologyπ_naturality, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change S.homologyπ (cyclesMap (scalarMap 3) z) = S.homologyπ z
  have h := congrArg S.homologyπ (scalar_three_cycle_boundary z)
  rw [map_add] at h
  have hb : S.homologyπ (S.toCycles ((2 : R) * (cycleValue z).1)) = 0 := by
    change (S.toCycles ≫ S.homologyπ) _ = 0
    rw [S.toCycles_comp_homologyπ]
  rw [hb, add_zero] at h
  exact h

theorem scalar_three_homology_isIso : IsIso (homologyMap (scalarMap 3)) := by
  rw [scalar_three_homology_id]
  infer_instance

theorem scalar_three_cycles_not_epi : ¬ Epi (cyclesMap (scalarMap 3)) := by
  intro h
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (cyclesMap (scalarMap 3))).mp h
    (cycle (1, 0) (by rw [g_apply]; simp))
  have e := congrArg (fun a : S.cycles => (cycleValue a).1) hz
  rw [cycleValue_scalar, cycle_value] at e
  have he : (3 : R) * (cycleValue z).1 = 1 := by
    simpa only [Prod.smul_fst, nsmul_eq_mul] using e
  exact (by decide : ∀ a : R, (3 : R) * a ≠ 1) (cycleValue z).1 he

theorem scalar_two_cycles_boundary (z : S.cycles) :
    cyclesMap (scalarMap 2) z = S.toCycles (cycleValue z).1 := by
  apply (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
  change cycleValue (cyclesMap (scalarMap 2) z) = cycleValue (S.toCycles (cycleValue z).1)
  rw [cycleValue_scalar, cycleValue_boundary, f_apply]
  simp only [Prod.smul_def, nsmul_eq_mul]
  rw [cycle_condition z]

theorem scalar_two_homology_zero : homologyMap (scalarMap 2) = 0 := by
  apply (cancel_epi S.homologyπ).1
  rw [homologyπ_naturality, comp_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change S.homologyπ (cyclesMap (scalarMap 2) z) = 0
  rw [scalar_two_cycles_boundary]
  change (S.toCycles ≫ S.homologyπ) _ = 0
  rw [S.toCycles_comp_homologyπ]

theorem scalar_two_kills_nonzero_class :
    homologyMap (scalarMap 2) classA = 0 ∧ classA ≠ 0 := by
  constructor
  · rw [scalar_two_homology_zero]
  · exact classA_ne_zero

def secondProjection : P ⟶ M := ModuleCat.ofHom (LinearMap.snd ℤ R R)

theorem secondProjection_boundary : f ≫ secondProjection = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (f a).2 = 0
  rw [f_apply]

def opcycleReader : S.opcycles ⟶ M :=
  S.descOpcycles secondProjection secondProjection_boundary

def opcycleClass : S.opcycles := S.pOpcycles (0, 2)

theorem opcycleClass_read : opcycleReader opcycleClass = (2 : R) :=
  congrArg (fun a : P ⟶ M => a (0, 2))
    (S.p_descOpcycles secondProjection secondProjection_boundary)

theorem opcycleClass_ne_zero : opcycleClass ≠ 0 := by
  intro h
  have e := opcycleClass_read
  rw [h, map_zero] at e
  exact (by decide : (0 : R) ≠ 2) e

theorem scalar_three_opcycle_kills : opcyclesMap (scalarMap 3) opcycleClass = 0 := by
  have h := congrArg (fun a : P ⟶ S.opcycles => a (0, 2)) (p_opcyclesMap (scalarMap 3))
  change opcyclesMap (scalarMap 3) opcycleClass =
    S.pOpcycles ((scalarMap 3).τ₂ (0, 2)) at h
  rw [scalarMap_middle_apply, show (3 : ℕ) • ((0, 2) : R × R) = 0 by decide,
    map_zero] at h
  exact h

theorem scalar_three_opcycles_not_mono : ¬ Mono (opcyclesMap (scalarMap 3)) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective (opcyclesMap (scalarMap 3))).mp h
  have he : opcyclesMap (scalarMap 3) opcycleClass = opcyclesMap (scalarMap 3) 0 := by
    rw [scalar_three_opcycle_kills, map_zero]
  exact opcycleClass_ne_zero (hi he)

theorem opcycleClass_outside_cycles : S.fromOpcycles opcycleClass = (4 : R) := by
  have h := congrArg (fun a : P ⟶ M => a (0, 2)) S.p_fromOpcycles
  change S.fromOpcycles opcycleClass = g (0, 2) at h
  calc
    _ = g (0, 2) := h
    _ = 4 := by rw [g_apply]; norm_num

example : IsIso (homologyMap (scalarMap 3)) ∧ ¬ Epi (cyclesMap (scalarMap 3)) :=
  ⟨scalar_three_homology_isIso, scalar_three_cycles_not_epi⟩

example : ¬ Mono (opcyclesMap (scalarMap 3)) ∧ opcycleClass ≠ 0 :=
  ⟨scalar_three_opcycles_not_mono, opcycleClass_ne_zero⟩

example : homologyMap (scalarMap 2) classA = 0 ∧ classA ≠ 0 :=
  scalar_two_kills_nonzero_class

end MathlibExtTest.HomologyCoverageZModSix
