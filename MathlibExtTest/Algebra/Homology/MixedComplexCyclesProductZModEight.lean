/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Limits
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesLimitNaturality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Original mixed-product cycles with nonidentity coefficient maps

The mixed complex has `ZMod 8` in every natural chain degree, differential multiplication
by four, and mixed operator zero. Its degree-one cycles contain the nonzero element two.
The original mixed-complex product cone lifts the integer map to this cycle in each factor.

Scalar three in the first factor and scalar five in the second send the original cycle
projections `(2,2)` to `(6,2)`. The native cycle-limit comparison and its naturality retain
these same maps and readouts. The homology-quotient square uses the original quotient;
no homology-limit isomorphism or injective-complex property is an input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

namespace MathlibExtTest.MixedComplexCyclesProductZModEight

private abbrev C := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of ℤ (ZMod 8)
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev c := ComplexShape.down ℕ
private abbrev J := Discrete (Fin 2)

private def four : A ⟶ A :=
  ModuleCat.ofHom ((4 : ℤ) • (LinearMap.id : ZMod 8 →ₗ[ℤ] ZMod 8))

private lemma four_sq : four ≫ four = 0 := by
  apply ModuleCat.hom_ext
  ext x
  change (4 : ℤ) • ((4 : ℤ) • x) = 0
  simp only [smul_smul]
  norm_num [zsmul_eq_mul]

private abbrev chain : ChainComplex C ℕ :=
  ChainComplex.of (fun _ => A) (fun _ => four) (fun _ => four_sq)

private def M : MixedComplex C where
  underlying := chain
  B _ := 0
  B_sq _ := by simp
  B_b_zero := by simp
  anticomm _ := by simp

private abbrev integerChain : ChainComplex C ℕ :=
  ChainComplex.of (fun _ => Z) (fun _ => 0) (by intro n; simp)

private def S : MixedComplex C where
  underlying := integerChain
  B _ := 0
  B_sq _ := by simp
  B_b_zero := by simp
  anticomm _ := by simp

private def twice : Z ⟶ A := ModuleCat.ofHom
  { toFun := fun z => z • (2 : ZMod 8)
    map_add' := by intro x y; exact add_smul x y (2 : ZMod 8)
    map_smul' := by
      intro r z
      simpa only [smul_eq_mul, RingHom.id_apply] using mul_smul r z (2 : ZMod 8) }

private lemma twice_four : twice ≫ four = 0 := by
  apply ModuleCat.hom_ext
  ext z
  change (4 : ℤ) • (z • (2 : ZMod 8)) = 0
  rw [smul_comm]
  have h : (4 : ℤ) • (2 : ZMod 8) = 0 := by norm_num [zsmul_eq_mul]
  rw [h, smul_zero]

private def rawMap : S ⟶ M where
  underlying := ChainComplex.ofHom (fun _ => twice) (fun n => by
    simpa only [S, M, integerChain, chain, ChainComplex.of_d, zero_comp] using twice_four)
  comm_B' _ := by simp [S, M]

private def scalar (a : ℤ) : M ⟶ M where
  underlying := ChainComplex.ofHom
    (fun _ => ModuleCat.ofHom (a • (LinearMap.id : ZMod 8 →ₗ[ℤ] ZMod 8))) (fun n => by
      simp only [M, chain, ChainComplex.of_d]
      apply ModuleCat.hom_ext
      ext x
      change (4 : ℤ) • (a • x) = a • ((4 : ℤ) • x)
      exact smul_comm (4 : ℤ) a x)
  comm_B' _ := by simp [M]

private lemma scalar_apply (a : ℤ) (n : ℕ) (x : ZMod 8) :
    ((scalar a).underlying.f n).hom x = a • x := by
  change (a • (LinearMap.id : ZMod 8 →ₗ[ℤ] ZMod 8)) x = a • x
  rw [LinearMap.smul_apply, LinearMap.id_apply]

private abbrev D : J ⥤ MixedComplex C := (Functor.const J).obj M

private def rawCone : Cone D where
  pt := S
  π :=
    { app := fun _ => rawMap
      naturality := by intro j k f; simp [D] }

private abbrev mixedCone : Cone D := MixedComplex.limitCone D
private abbrev L : MixedComplex C := mixedCone.pt
private abbrev U := MixedComplex.underlyingFunctor C
private abbrev F := D ⋙ U
private abbrev s : Cone F := U.mapCone mixedCone
private abbrev K : ChainComplex C ℕ := s.pt

private def hEval (n : ℕ) : IsLimit ((HomologicalComplex.eval C c n).mapCone s) :=
  (MixedComplex.isLimitLimitConeEval D n).ofIsoLimit
    (Functor.mapConeMapCone (H := U) (H' := HomologicalComplex.eval C c n) mixedCone).symm

private def rawLimit : S ⟶ L := (MixedComplex.isLimitLimitCone D).lift rawCone

private lemma rawLimit_fac (j : J) : rawLimit ≫ mixedCone.π.app j = rawMap :=
  (MixedComplex.isLimitLimitCone D).fac rawCone j

private def rawCycleMap : Z ⟶ K.cycles 1 :=
  K.liftCycles (rawLimit.underlying.f 1) 0 ((ComplexShape.down ℕ).next_eq' (by simp)) (by
    simpa only [S, integerChain, ChainComplex.of_d, zero_comp] using
      rawLimit.underlying.comm 1 0)

private def rawCycle : K.cycles 1 := rawCycleMap.hom (1 : ℤ)

private def read (j : J) : K.cycles 1 ⟶ A :=
  cyclesMap (s.π.app j) 1 ≫ M.underlying.iCycles 1

private lemma rawCycle_projection_map (j : J) : rawCycleMap ≫ read j = twice := by
  have h := congrArg (fun f : S ⟶ M => f.underlying.f 1) (rawLimit_fac j)
  change rawLimit.underlying.f 1 ≫ (s.π.app j).f 1 = twice at h
  simpa only [rawCycleMap, read, cyclesMap_i, liftCycles_i_assoc] using h

private lemma rawCycle_read (j : J) : (read j).hom rawCycle = 2 := by
  have h := ConcreteCategory.congr_hom (rawCycle_projection_map j) (1 : ℤ)
  change (read j).hom rawCycle = (1 : ℤ) • (2 : ZMod 8) at h
  simpa only [one_smul] using h

private abbrev j0 : J := ⟨0⟩
private abbrev j1 : J := ⟨1⟩

private lemma rawCycle_nonzero : rawCycle ≠ 0 := by
  intro hzero
  have h := rawCycle_read j0
  rw [hzero, map_zero] at h
  norm_num at h

private def coefficient : D ⟶ D :=
  Discrete.natTrans (fun j => scalar (if j.as = 0 then (3 : ℤ) else 5))

private def mixedConeMap : ConeMorphism ((Cone.postcompose coefficient).obj mixedCone)
    mixedCone where
  hom := (MixedComplex.isLimitLimitCone D).lift ((Cone.postcompose coefficient).obj mixedCone)
  w j := (MixedComplex.isLimitLimitCone D).fac ((Cone.postcompose coefficient).obj mixedCone) j

private def complexConeMap :
    ConeMorphism ((Cone.postcompose (Functor.whiskerRight coefficient U)).obj s) s where
  hom := mixedConeMap.hom.underlying
  w j := by
    have h := congrArg (fun f : L ⟶ M => f.underlying) (mixedConeMap.w j)
    change mixedConeMap.hom.underlying ≫ (mixedCone.π.app j).underlying =
      (mixedCone.π.app j).underlying ≫ (coefficient.app j).underlying at h
    change mixedConeMap.hom.underlying ≫ (mixedCone.π.app j).underlying =
      (mixedCone.π.app j).underlying ≫ (coefficient.app j).underlying
    exact h

private abbrev E := cycleConeLimitIso s hEval 1
private abbrev limitCoefficient :=
  limMap (Functor.whiskerRight (Functor.whiskerRight coefficient U) (cyclesFunctor C c 1))

private lemma cycle_limit_naturality :
    cyclesMap complexConeMap.hom 1 ≫ E.hom = E.hom ≫ limitCoefficient := by
  simpa only [E, limitCoefficient] using
    cycleConeLimitIso_naturality s s hEval hEval 1
      (Functor.whiskerRight coefficient U) complexConeMap

private lemma cycle_projection_square (j : J) :
    cyclesMap complexConeMap.hom 1 ≫ cyclesMap (s.π.app j) 1 =
      cyclesMap (s.π.app j) 1 ≫ cyclesMap (coefficient.app j).underlying 1 := by
  have h := congrArg
    (fun f => f ≫ limit.π (F ⋙ cyclesFunctor C c 1) j) cycle_limit_naturality
  simpa only [E, limitCoefficient, Category.assoc, cycleConeLimitIso_π,
    cycleConeLimitIso_π_assoc, limMap_π,
    whiskerRight_app, cyclesFunctor_map, MixedComplex.underlyingFunctor_map] using h

private lemma cycle_term_square (j : J) :
    cyclesMap complexConeMap.hom 1 ≫ read j = read j ≫ (coefficient.app j).underlying.f 1 := by
  have h := congrArg (fun f => f ≫ M.underlying.iCycles 1) (cycle_projection_square j)
  simpa only [read, Category.assoc, cyclesMap_i, cyclesMap_i_assoc] using h

private def movedCycle : K.cycles 1 := (cyclesMap complexConeMap.hom 1).hom rawCycle

private lemma movedCycle_read (j : J) :
    (read j).hom movedCycle = (if j.as = 0 then (3 : ℤ) else 5) • (2 : ZMod 8) := by
  have h := ConcreteCategory.congr_hom (cycle_term_square j) rawCycle
  change (read j).hom movedCycle =
    ((coefficient.app j).underlying.f 1).hom ((read j).hom rawCycle) at h
  rw [rawCycle_read] at h
  exact h.trans (scalar_apply (if j.as = 0 then (3 : ℤ) else 5) 1 (2 : ZMod 8))

private lemma movedCycle_reads : (read j0).hom movedCycle = 6 ∧
    (read j1).hom movedCycle = 2 := by
  constructor
  · simpa [j0, zsmul_eq_mul] using movedCycle_read j0
  · simpa [j1, zsmul_eq_mul] using movedCycle_read j1

private lemma movedCycle_ne_raw : movedCycle ≠ rawCycle := by
  intro hzero
  have h := congrArg (fun x => (read j0).hom x) hzero
  rw [movedCycle_reads.1, rawCycle_read] at h
  norm_num at h

private lemma movedCycle_nonzero : movedCycle ≠ 0 := by
  intro hzero
  have h := movedCycle_reads.1
  rw [hzero, map_zero] at h
  norm_num at h

private def limitRead (j : J) : limit (F ⋙ cyclesFunctor C c 1) ⟶ A :=
  limit.π (F ⋙ cyclesFunctor C c 1) j ≫ M.underlying.iCycles 1

private lemma E_read (j : J) : E.hom ≫ limitRead j = read j := by
  simpa only [E, limitRead, read, Category.assoc] using
    congrArg (fun f => f ≫ M.underlying.iCycles 1) (cycleConeLimitIso_π s hEval 1 j)

private lemma limit_rawCycle_read (j : J) : (limitRead j).hom (E.hom.hom rawCycle) = 2 := by
  have h := ConcreteCategory.congr_hom (E_read j) rawCycle
  change (limitRead j).hom (E.hom.hom rawCycle) = (read j).hom rawCycle at h
  exact h.trans (rawCycle_read j)

/-- The original differential kills two, and the actual product cycle is nonzero. -/
example : four.hom (2 : ZMod 8) = 0 ∧ rawCycle ≠ 0 := by
  refine ⟨?_, rawCycle_nonzero⟩
  change (4 : ℤ) • (2 : ZMod 8) = 0
  norm_num [zsmul_eq_mul]

/-- Original mixed-product projections and the native cycle-limit projections both read two. -/
example : (read j0).hom rawCycle = 2 ∧ (read j1).hom rawCycle = 2 ∧
    (limitRead j0).hom (E.hom.hom rawCycle) = 2 ∧
    (limitRead j1).hom (E.hom.hom rawCycle) = 2 :=
  ⟨rawCycle_read j0, rawCycle_read j1, limit_rawCycle_read j0, limit_rawCycle_read j1⟩

/-- Scalar three and scalar five act on the same actual mixed-product cycle. -/
example : (read j0).hom movedCycle = 6 ∧ (read j1).hom movedCycle = 2 := movedCycle_reads

/-- The mapped cycle is nonzero and differs from the original cycle,
detected in the first factor. -/
example : movedCycle ≠ rawCycle ∧ movedCycle ≠ 0 :=
  ⟨movedCycle_ne_raw, movedCycle_nonzero⟩

/-- The importing naturality API identifies the same mapped cycle on the actual cycle limit. -/
example : E.hom.hom movedCycle = limitCoefficient.hom (E.hom.hom rawCycle) := by
  have h := ConcreteCategory.congr_hom cycle_limit_naturality rawCycle
  change E.hom.hom movedCycle = limitCoefficient.hom (E.hom.hom rawCycle) at h
  exact h

/-- The original homology quotient commutes with this same cycle and limit comparison. -/
example :
    (s.pt.homologyπ 1 ≫ limit.lift (F ⋙ homologyFunctor C c 1)
      ((homologyFunctor C c 1).mapCone s)).hom rawCycle =
    (E.hom ≫ limMap (Functor.whiskerLeft F (natTransHomologyπ C c 1))).hom rawCycle := by
  exact ConcreteCategory.congr_hom (cycleConeLimitIso_homologyπ s hEval 1) rawCycle

end MathlibExtTest.MixedComplexCyclesProductZModEight
