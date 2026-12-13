/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.MixedComplex.Limits
import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesLimitFunctorTransport
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Tactic.NormNum

/-!
# Integer coefficient transport of mixed-product cycles

The mixed complex over `ℤ/8` has differential multiplication by four and mixed
operator zero. Its product has a cycle with projections `(2,2)`. Restriction
to integer coefficients preserves this cycle; multiplication by three and five
on the two factors sends its projections to `(6,2)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.CyclesLimitZModEightRestrictionTransport

private abbrev S := ZMod 8
private abbrev C := ModuleCat.{0} S
private abbrev E := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of S S
private abbrev c := ComplexShape.down ℕ
private abbrev J := Discrete (Fin 2)
private def four : A ⟶ A := ModuleCat.ofHom ((4 : S) • (LinearMap.id : S →ₗ[S] S))
private def twice : A ⟶ A := ModuleCat.ofHom ((2 : S) • (LinearMap.id : S →ₗ[S] S))

private lemma four_sq : four ≫ four = 0 := by
  apply ModuleCat.hom_ext
  ext x
  change (4 : S) • ((4 : S) • x) = 0
  simp only [smul_smul]
  norm_num [smul_eq_mul]

private lemma twice_four : twice ≫ four = 0 := by
  apply ModuleCat.hom_ext
  ext x
  change (4 : S) • ((2 : S) • x) = 0
  simp only [smul_smul]
  norm_num [smul_eq_mul]

private abbrev chain : ChainComplex C ℕ :=
  ChainComplex.of (fun _ => A) (fun _ => four) (fun _ => four_sq)

private def M : MixedComplex C where
  underlying := chain
  B _ := 0
  B_sq _ := by simp
  B_b_zero := by simp
  anticomm _ := by simp

private abbrev D : J ⥤ MixedComplex C := (Functor.const J).obj M
private abbrev U := MixedComplex.underlyingFunctor C
private abbrev T := D ⋙ U
private abbrev mixedCone := MixedComplex.limitCone D
private abbrev s : Cone T := U.mapCone mixedCone
private abbrev K : ChainComplex C ℕ := s.pt

private def hEval (n : ℕ) : IsLimit ((eval C c n).mapCone s) :=
  (MixedComplex.isLimitLimitConeEval D n).ofIsoLimit
    (Functor.mapConeMapCone (H := U) (H' := eval C c n) mixedCone).symm

private def termCone : Cone (T ⋙ eval C c 1) where
  pt := A
  π := { app := fun _ => twice, naturality := by intro j k f; simp [T, D] }

private def term : A ⟶ K.X 1 := (hEval 1).lift termCone

private lemma term_fac (j : J) : term ≫ (s.π.app j).f 1 = twice := by
  simpa only [term, termCone, Functor.mapCone_π_app, eval_map] using
    (hEval 1).fac termCone j

private lemma term_cycle : term ≫ K.d 1 0 = 0 := by
  apply (hEval 0).hom_ext
  intro j
  change (term ≫ K.d 1 0) ≫ (s.π.app j).f 0 = 0 ≫ (s.π.app j).f 0
  rw [zero_comp, Category.assoc, ← (s.π.app j).comm 1 0, ← Category.assoc, term_fac]
  simpa only [T, D, U, M, chain, ChainComplex.of_d] using twice_four

private def rawMap : A ⟶ K.cycles 1 :=
  K.liftCycles term 0 ((ComplexShape.down ℕ).next_eq' (by simp)) term_cycle

private def read (j : J) : K.cycles 1 ⟶ A :=
  cyclesMap (s.π.app j) 1 ≫ M.underlying.iCycles 1

private lemma raw_fac (j : J) : rawMap ≫ read j = twice := by
  simpa only [rawMap, read, Category.assoc, cyclesMap_i, liftCycles_i_assoc] using term_fac j

private def scalar (a : S) : M ⟶ M where
  underlying := ChainComplex.ofHom
    (fun _ => ModuleCat.ofHom (a • (LinearMap.id : S →ₗ[S] S))) (fun n => by
      simp only [M, chain, ChainComplex.of_d]
      apply ModuleCat.hom_ext
      ext x
      change (4 : S) • (a • x) = a • ((4 : S) • x)
      exact smul_comm (4 : S) a x)
  comm_B' _ := by simp [M]

private def coefficient : D ⟶ D :=
  Discrete.natTrans (fun j => scalar (if j.as = 0 then (3 : S) else 5))

private abbrev G : C ⥤ E := ModuleCat.restrictScalars (Int.castRingHom S)
private instance : G.IsRightAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom S)).isRightAdjoint
private abbrev mappedCone := (G.mapHomologicalComplex c).mapCone s
private def hMapped (n : ℕ) : IsLimit ((eval E c n).mapCone mappedCone) := by
  change IsLimit (G.mapCone ((eval C c n).mapCone s))
  exact isLimitOfPreserves G (hEval n)

private abbrev TC := T ⋙ cyclesFunctor C c 1
private abbrev TD := (T ⋙ G.mapHomologicalComplex c) ⋙ cyclesFunctor E c 1
private abbrev eC := cycleConeLimitIso s hEval 1
private abbrev eD := cycleConeLimitIso mappedCone hMapped 1
private abbrev eT := cyclesFunctorCompMapDiagramIso G T 1
private abbrev path := G.map eC.hom ≫ (preservesLimitIso G TC).hom ≫
  (HasLimit.isoOfNatIso eT).hom

/-- Coefficient transport uses the underlying mixed-product cone. -/
theorem actual_mixed_cone_transport :
    path = (cyclesFunctorCompMapIso G 1).hom.app K ≫ eD.hom := by
  simpa only [path, eC, eD, eT, mappedCone, hMapped] using
    cycleConeLimitIso_mapOfFiniteLimits G c s hEval 1

private def targetRead (j : J) : limit TD ⟶ G.obj A :=
  limit.π TD j ≫ ((G.mapHomologicalComplex c).obj M.underlying).iCycles 1

private lemma path_read (j : J) : path ≫ targetRead j = G.map (read j) := by
  calc
    _ = (((cyclesFunctorCompMapIso G 1).hom.app K ≫ eD.hom) ≫ limit.π TD j) ≫
        ((G.mapHomologicalComplex c).obj M.underlying).iCycles 1 := by
      rw [actual_mixed_cone_transport]
      simp only [targetRead, Category.assoc]
    _ = ((cyclesFunctorCompMapIso G 1).hom.app K ≫
        cyclesMap ((G.mapHomologicalComplex c).map (s.π.app j)) 1) ≫
          ((G.mapHomologicalComplex c).obj M.underlying).iCycles 1 := by
      simp only [Category.assoc, cycleConeLimitIso_π_assoc, Functor.mapCone_π_app]
    _ = (G.map (cyclesMap (s.π.app j) 1) ≫
        (cyclesFunctorCompMapIso G 1).hom.app (T.obj j)) ≫
          ((G.mapHomologicalComplex c).obj M.underlying).iCycles 1 :=
      congrArg (fun f => f ≫ ((G.mapHomologicalComplex c).obj M.underlying).iCycles 1)
        ((cyclesFunctorCompMapIso G 1).hom.naturality (s.π.app j)).symm
    _ = G.map (cyclesMap (s.π.app j) 1) ≫ G.map (M.underlying.iCycles 1) := by
      rw [Category.assoc, cyclesFunctorCompMapIso_i]
    _ = G.map (read j) := by rw [read, G.map_comp]

private def imageMap : G.obj A ⟶ limit TD := G.map rawMap ≫ path
private def imageCycle : limit TD := imageMap.hom (1 : S)

private lemma image_fac (j : J) : imageMap ≫ targetRead j = G.map twice := by
  rw [imageMap, Category.assoc, path_read, ← G.map_comp, raw_fac]

private lemma image_read (j : J) : (targetRead j).hom imageCycle = 2 := by
  have h := ConcreteCategory.congr_hom (image_fac j) (1 : S)
  change (targetRead j).hom imageCycle = twice.hom (1 : S) at h
  simpa only [twice, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one] using h

private abbrev η := Functor.whiskerRight (Functor.whiskerRight coefficient U)
  (G.mapHomologicalComplex c)
private abbrev moved := limMap (Functor.whiskerRight η (cyclesFunctor E c 1))
private def movedCycle : limit TD := moved.hom imageCycle
private abbrev imageScalar (j : J) := ((G.mapHomologicalComplex c).map
  (coefficient.app j).underlying).f 1

/-- Restriction preserves the scalar-three and scalar-five functions. -/
theorem integer_coefficient_maps (j : J) (x : S) :
    imageScalar j x = (if j.as = 0 then (3 : ℤ) else 5) • x := by
  change (((if j.as = 0 then (3 : S) else 5) • (LinearMap.id : S →ₗ[S] S)) x) = _
  by_cases h : j.as = 0 <;>
    simp [h, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, zsmul_eq_mul]

private lemma moved_read_square (j : J) :
    moved ≫ targetRead j = targetRead j ≫ imageScalar j := by
  dsimp only [moved, targetRead, imageScalar]
  rw [← Category.assoc, limMap_π]
  simp only [whiskerRight_app, cyclesFunctor_map, MixedComplex.underlyingFunctor_map]
  rw [Category.assoc, cyclesMap_i]
  simp only [Category.assoc]

private lemma moved_read (j : J) :
    (targetRead j).hom movedCycle = (if j.as = 0 then (3 : S) else 5) * 2 := by
  have h := ConcreteCategory.congr_hom (moved_read_square j) imageCycle
  change (targetRead j).hom movedCycle = imageScalar j ((targetRead j).hom imageCycle) at h
  rw [image_read] at h
  have hs : imageScalar j (2 : S) = (if j.as = 0 then (3 : S) else 5) * 2 := by
    change (((scalar (if j.as = 0 then (3 : S) else 5)).underlying.f 1).hom (2 : S)) = _
    change (((if j.as = 0 then (3 : S) else 5) • (LinearMap.id : S →ₗ[S] S)) (2 : S)) = _
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  exact h.trans hs

/-- The cycle projections are `(2,2)`, and their coefficient image is `(6,2)`. -/
theorem coefficient_transport_readouts :
    (targetRead ⟨0⟩).hom imageCycle = 2 ∧ (targetRead ⟨1⟩).hom imageCycle = 2 ∧
      (targetRead ⟨0⟩).hom movedCycle = 6 ∧ (targetRead ⟨1⟩).hom movedCycle = 2 := by
  refine ⟨image_read _, image_read _, ?_, ?_⟩
  · simpa using moved_read (⟨0⟩ : J)
  · simpa using moved_read (⟨1⟩ : J)

/-- The differential has a proper kernel containing the nonzero transported cycle. -/
theorem proper_kernel_and_nonzero_cycle : four.hom (1 : S) ≠ 0 ∧ imageCycle ≠ 0 := by
  constructor
  · norm_num [four, smul_eq_mul]
  · intro hzero
    have h := image_read (⟨0⟩ : J)
    rw [hzero, map_zero] at h
    norm_num at h

theorem coefficient_move_changes_cycle : movedCycle ≠ imageCycle := by
  intro hzero
  have h := congrArg (fun x => (targetRead (⟨0⟩ : J)).hom x) hzero
  rw [coefficient_transport_readouts.2.2.1, coefficient_transport_readouts.1] at h
  norm_num at h

end MathlibExtTest.CyclesLimitZModEightRestrictionTransport
