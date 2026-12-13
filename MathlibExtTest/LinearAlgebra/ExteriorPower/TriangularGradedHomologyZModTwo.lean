/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.ProductFiltration.AssociatedGradedMap
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Ring

/-!+# Nonzero homology of two integer exterior-filtration layers

The integer triangular map `(x,y) ↦ (2x+y,2y)` preserves the first summand.
Its degree-one exterior map therefore preserves the native product filtration
`F¹⁰ ⊇ F¹¹ ⊇ F¹²`, whose endpoints are the whole module and zero. The map
on each adjacent-stage quotient has coordinate multiplication by two.
The off-diagonal entry is present in the filtered map and disappears on
these actual associated grades.

The two-term complexes of the stages and grades use those induced maps.
Each grade's degree-zero homology is identified with `ZMod 2` by the native
opcycles cokernel and an explicit exact, surjective reduction map. The raw
mixed unit class has readout one, is nonzero, and is killed by two in both
homology layers. No homology comparison is supplied as an input.

The first-layer mixed section is the literal exterior vector `ι₁(1,0)`.
Its native filtration representative maps to twice itself under the stage
map and under the adjacent-grade quotient. Its original homology projection
is the same nonzero class with readout one.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open exteriorPower.ProductFiltration
open scoped TensorProduct ZeroObject

namespace MathlibExtTest.TriangularGradedHomologyZModTwo

private def delta : FirstSummandMap (R := ℤ) (M := ℤ) (N := ℤ) (M' := ℤ) (N' := ℤ) where
  map :=
    { toFun := fun p => (2 * p.1 + p.2, 2 * p.2)
      map_add' := by
        intro p q
        apply Prod.ext <;> dsimp <;> ring
      map_smul' := by
        intro r p
        change (2 * (r • p.1) + r • p.2, 2 * (r • p.2)) =
          (r • (2 * p.1 + p.2), r • (2 * p.2))
        simp only [smul_eq_mul]
        apply Prod.ext <;> ring }
  first := (2 : ℤ) • LinearMap.id
  first_commutes := by
    apply LinearMap.ext
    intro x
    change (2 * x + 0, 2 * 0) = ((2 : ℤ) • x, 0)
    simp only [smul_eq_mul, add_zero, mul_zero]

private lemma first_value (x : ℤ) : delta.first x = 2 * x := by
  simp only [delta, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]

private lemma relative_value (x : ℤ) : delta.relative x = 2 * x := rfl

private abbrev E₀ := exteriorPower.zeroEquiv ℤ ℤ
private abbrev E₁ := exteriorPower.oneEquiv ℤ ℤ
private abbrev G (q : Fin 2) := associatedGraded ℤ ℤ ℤ 1 q.val

private def coordinate₀ : G 0 ≃ₗ[ℤ] ℤ :=
  (associatedGradedEquiv ℤ ℤ ℤ 1 0 (by decide)).trans
    ((TensorProduct.congr E₀ E₁).trans (TensorProduct.lid ℤ ℤ))

private def coordinate₁ : G 1 ≃ₗ[ℤ] ℤ :=
  (associatedGradedEquiv ℤ ℤ ℤ 1 1 (by decide)).trans
    ((TensorProduct.congr E₁ E₀).trans (TensorProduct.lid ℤ ℤ))

private lemma coordinate₀_mixed (x : ⋀[ℤ]^0 ℤ) (y : ⋀[ℤ]^1 ℤ) :
    coordinate₀ (mixedClass ℤ ℤ ℤ 1 0 (by decide) (x ⊗ₜ[ℤ] y)) = E₀ x * E₁ y := by
  change (TensorProduct.lid ℤ ℤ) ((TensorProduct.congr E₀ E₁)
    (associatedGradedEquiv ℤ ℤ ℤ 1 0 (by decide)
      (mixedClass ℤ ℤ ℤ 1 0 (by decide) (x ⊗ₜ[ℤ] y)))) = _
  rw [associatedGradedEquiv_mixedClass, TensorProduct.congr_tmul, TensorProduct.lid_tmul]
  rfl

private lemma coordinate₁_mixed (x : ⋀[ℤ]^1 ℤ) (y : ⋀[ℤ]^0 ℤ) :
    coordinate₁ (mixedClass ℤ ℤ ℤ 1 1 (by decide) (x ⊗ₜ[ℤ] y)) = E₁ x * E₀ y := by
  change (TensorProduct.lid ℤ ℤ) ((TensorProduct.congr E₁ E₀)
    (associatedGradedEquiv ℤ ℤ ℤ 1 1 (by decide)
      (mixedClass ℤ ℤ ℤ 1 1 (by decide) (x ⊗ₜ[ℤ] y)))) = _
  rw [associatedGradedEquiv_mixedClass, TensorProduct.congr_tmul, TensorProduct.lid_tmul]
  rfl

private lemma zero_map (f : ℤ →ₗ[ℤ] ℤ) (x : ⋀[ℤ]^0 ℤ) :
    E₀ (exteriorPower.map 0 f x) = E₀ x :=
  LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality f) x

private lemma one_map (f : ℤ →ₗ[ℤ] ℤ) (x : ⋀[ℤ]^1 ℤ) :
    E₁ (exteriorPower.map 1 f x) = f (E₁ x) :=
  LinearMap.congr_fun (exteriorPower.oneEquiv_naturality f) x

private lemma coordinate₀_gradeMap (z : G 0) :
    coordinate₀ (delta.gradeMap 1 0 z) = 2 * coordinate₀ z := by
  obtain ⟨t, rfl⟩ := mixedClass_surjective ℤ ℤ ℤ 1 0 (by decide) z
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, ht, hu, mul_add]
  | tmul x y =>
    rw [FirstSummandMap.gradeMap_mixed_tmul]
    simp only [coordinate₀_mixed, zero_map, one_map, relative_value]
    ring

private lemma coordinate₁_gradeMap (z : G 1) :
    coordinate₁ (delta.gradeMap 1 1 z) = 2 * coordinate₁ z := by
  obtain ⟨t, rfl⟩ := mixedClass_surjective ℤ ℤ ℤ 1 1 (by decide) z
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, ht, hu, mul_add]
  | tmul x y =>
    rw [FirstSummandMap.gradeMap_mixed_tmul]
    simp only [coordinate₁_mixed, one_map, zero_map, first_value]
    ring

private def coordinate (q : Fin 2) : G q ≃ₗ[ℤ] ℤ := by
  fin_cases q
  · exact coordinate₀
  · exact coordinate₁

private lemma coordinate_gradeMap (q : Fin 2) (z : G q) :
    coordinate q (delta.gradeMap 1 q.val z) = 2 * coordinate q z := by
  fin_cases q
  · exact coordinate₀_gradeMap z
  · exact coordinate₁_gradeMap z

private def mixedUnit (q : Fin 2) : G q := by
  fin_cases q
  · exact mixedClass ℤ ℤ ℤ 1 0 (by decide) (E₀.symm 1 ⊗ₜ[ℤ] E₁.symm 1)
  · exact mixedClass ℤ ℤ ℤ 1 1 (by decide) (E₁.symm 1 ⊗ₜ[ℤ] E₀.symm 1)

private lemma coordinate_mixedUnit (q : Fin 2) : coordinate q (mixedUnit q) = 1 := by
  fin_cases q
  · change coordinate₀ (mixedClass ℤ ℤ ℤ 1 0 (by decide)
      (E₀.symm 1 ⊗ₜ[ℤ] E₁.symm 1)) = 1
    rw [coordinate₀_mixed, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, one_mul]
  · change coordinate₁ (mixedClass ℤ ℤ ℤ 1 1 (by decide)
      (E₁.symm 1 ⊗ₜ[ℤ] E₀.symm 1)) = 1
    rw [coordinate₁_mixed, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, one_mul]

private def integerReduction : ℤ →ₗ[ℤ] ZMod 2 where
  toFun z := z
  map_add' := Int.cast_add
  map_smul' := by
    intro r z
    simp only [zsmul_eq_mul, Int.cast_mul]

private def reduction (q : Fin 2) : G q →ₗ[ℤ] ZMod 2 :=
  integerReduction.comp (coordinate q).toLinearMap

/-- Exactness is proved from the actual induced grade differential and reduction modulo two. -/
private lemma grade_exact (q : Fin 2) :
    Function.Exact (delta.gradeMap 1 q.val) (reduction q) := by
  apply LinearMap.exact_iff.mpr
  symm
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    change (coordinate q (delta.gradeMap 1 q.val x) : ZMod 2) = 0
    rw [coordinate_gradeMap, Int.cast_mul]
    norm_num
  · intro hz
    have hcast : (coordinate q z : ZMod 2) = 0 := hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (coordinate q z) 2).mp hcast
    refine ⟨(coordinate q).symm k, ?_⟩
    apply (coordinate q).injective
    rw [coordinate_gradeMap, LinearEquiv.apply_symm_apply]
    exact hk.symm

private lemma reduction_surjective (q : Fin 2) : Function.Surjective (reduction q) := by
  intro y
  obtain ⟨z, hz⟩ := (ZMod.intCast_surjective : Function.Surjective ((↑) : ℤ → ZMod 2)) y
  refine ⟨(coordinate q).symm z, ?_⟩
  change (coordinate q ((coordinate q).symm z) : ZMod 2) = y
  rw [LinearEquiv.apply_symm_apply]
  exact hz

private def twoTerm (A : Type) [AddCommGroup A] [Module ℤ A] (d : A →ₗ[ℤ] A) :
    ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (fun n => if n ≤ 1 then ModuleCat.of ℤ A else 0)
    (fun | 0 => ModuleCat.ofHom d | _ + 1 => 0)
    (by intro n; cases n <;> exact zero_comp)

private abbrev V := ⋀[ℤ]^1 (ℤ × ℤ)
private def totalComplex := twoTerm V (exteriorPower.map 1 delta.map)
private def stageComplex (q : ℕ) :=
  twoTerm (filtration ℤ ℤ ℤ 1 q) (delta.stageMap 1 q)
private def gradedComplex (q : Fin 2) := twoTerm (G q) (delta.gradeMap 1 q.val)

private def reductionCofork (q : Fin 2) : CokernelCofork ((gradedComplex q).d 1 0) :=
  CokernelCofork.ofπ (ModuleCat.ofHom (reduction q)) (by
    apply ModuleCat.hom_ext
    ext z
    exact (grade_exact q).apply_apply_eq_zero z)

private def reductionIsColimit (q : Fin 2) : IsColimit (reductionCofork q) :=
  ModuleCat.isColimitCokernelCofork ((gradedComplex q).d 1 0)
    (ModuleCat.ofHom (reduction q)) (grade_exact q) (reduction_surjective q)

/-- The graded homology comparison is constructed from the two actual cokernel coforks. -/
private def homologyZModIso (q : Fin 2) :
    (gradedComplex q).homology 0 ≅ ModuleCat.of ℤ (ZMod 2) :=
  ChainComplex.isoHomologyι₀ (gradedComplex q) ≪≫
    IsColimit.coconePointUniqueUpToIso
      ((gradedComplex q).opcyclesIsCokernel (rfl : (ComplexShape.down ℕ).prev 0 = 1))
      (reductionIsColimit q)

private lemma homologyZModIso_from_term (q : Fin 2) :
    (gradedComplex q).pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ (gradedComplex q)).inv ≫
      (homologyZModIso q).hom = ModuleCat.ofHom (reduction q) := by
  simp only [homologyZModIso, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    ((gradedComplex q).opcyclesIsCokernel (rfl : (ComplexShape.down ℕ).prev 0 = 1))
    (reductionIsColimit q) WalkingParallelPair.one

/-- This class starts with the actual mixed unit in the native adjacent-stage quotient. -/
private def rawHomologyClass (q : Fin 2) : (gradedComplex q).homology 0 :=
  ((gradedComplex q).pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ (gradedComplex q)).inv).hom
    (mixedUnit q)

private lemma rawHomologyClass_read (q : Fin 2) :
    (homologyZModIso q).hom.hom (rawHomologyClass q) = 1 := by
  have h := ConcreteCategory.congr_hom (homologyZModIso_from_term q) (mixedUnit q)
  change (homologyZModIso q).hom.hom (rawHomologyClass q) = reduction q (mixedUnit q) at h
  refine h.trans ?_
  change (coordinate q (mixedUnit q) : ZMod 2) = 1
  rw [coordinate_mixedUnit]
  rfl

private lemma rawHomologyClass_nonzero (q : Fin 2) : rawHomologyClass q ≠ 0 := by
  intro h
  have hr := rawHomologyClass_read q
  rw [h, map_zero] at hr
  norm_num at hr

private lemma rawHomologyClass_two (q : Fin 2) : (2 : ℤ) • rawHomologyClass q = 0 := by
  have hi := (ModuleCat.mono_iff_injective (homologyZModIso q).hom).mp (by infer_instance)
  apply hi
  rw [map_zsmul, rawHomologyClass_read, map_zero]
  norm_num [zsmul_eq_mul]

private def rawFirstVector : V :=
  exteriorPower.ιMulti ℤ 1 (fun _ : Fin 1 => ((1 : ℤ), (0 : ℤ)))

private lemma rawFirstVector_coordinate :
    exteriorPower.oneEquiv ℤ (ℤ × ℤ) rawFirstVector = ((1 : ℤ), (0 : ℤ)) := by
  rw [rawFirstVector, exteriorPower.oneEquiv_ιMulti]

private lemma first_unit_inclusion :
    exteriorPower.map 1 (LinearMap.inl ℤ ℤ ℤ) (E₁.symm 1) = rawFirstVector := by
  apply (exteriorPower.oneEquiv ℤ (ℤ × ℤ)).injective
  have h := LinearMap.congr_fun
    (exteriorPower.oneEquiv_naturality (LinearMap.inl ℤ ℤ ℤ)) (E₁.symm 1)
  change exteriorPower.oneEquiv ℤ (ℤ × ℤ)
      (exteriorPower.map 1 (LinearMap.inl ℤ ℤ ℤ) (E₁.symm 1)) = (E₁ (E₁.symm 1), 0) at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.trans rawFirstVector_coordinate.symm

private lemma zero_exterior_unit : (E₀.symm 1 : ExteriorAlgebra ℤ ℤ) = 1 := by
  have h : E₀.symm 1 = exteriorPower.ιMulti ℤ 0 (fun i : Fin 0 => Fin.elim0 i) := by
    apply E₀.injective
    rw [LinearEquiv.apply_symm_apply, exteriorPower.zeroEquiv_ιMulti]
  rw [h, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply]

private abbrev mixedFirstSection := gradeSection ℤ ℤ ℤ 1 1 (by decide)
  (E₁.symm 1 ⊗ₜ[ℤ] E₀.symm 1)

/-- The actual mixed section, rather than just its grade coordinate, is the literal first vector. -/
private lemma mixed_first_section_value : (mixedFirstSection : V) = rawFirstVector := by
  apply Subtype.ext
  change (injection ℤ ℤ ℤ 1 (index 1 1 (by decide))
      (E₁.symm 1 ⊗ₜ[ℤ] E₀.symm 1) : ExteriorAlgebra ℤ (ℤ × ℤ)) =
    (rawFirstVector : ExteriorAlgebra ℤ (ℤ × ℤ))
  rw [injection_tmul_val, zero_exterior_unit, map_one, mul_one]
  simpa only [exteriorPower.coe_map] using
    congrArg (fun v : V => (v : ExteriorAlgebra ℤ (ℤ × ℤ))) first_unit_inclusion

private def rawFirstStage : filtration ℤ ℤ ℤ 1 1 :=
  ⟨rawFirstVector, by
    rw [← mixed_first_section_value]
    exact mixedFirstSection.property⟩

private lemma mixed_first_section_eq : mixedFirstSection = rawFirstStage :=
  Subtype.ext mixed_first_section_value

/-- The literal first-vector filtration class is exactly the original mixed unit in grade one. -/
private lemma raw_first_stage_quotient :
    (Submodule.Quotient.mk (p := nextStage ℤ ℤ ℤ 1 1) rawFirstStage : G 1) = mixedUnit 1 := by
  change (Submodule.Quotient.mk rawFirstStage : G 1) = Submodule.Quotient.mk mixedFirstSection
  rw [mixed_first_section_eq]

/-- The native stage differential acts on the literal first-vector representative by two. -/
private lemma raw_first_stage_map : delta.stageMap 1 1 rawFirstStage = (2 : ℤ) • rawFirstStage := by
  apply Subtype.ext
  change exteriorPower.map 1 delta.map rawFirstVector = (2 : ℤ) • rawFirstVector
  apply (exteriorPower.oneEquiv ℤ (ℤ × ℤ)).injective
  have h := LinearMap.congr_fun (exteriorPower.oneEquiv_naturality delta.map) rawFirstVector
  change exteriorPower.oneEquiv ℤ (ℤ × ℤ)
      (exteriorPower.map 1 delta.map rawFirstVector) =
    delta.map (exteriorPower.oneEquiv ℤ (ℤ × ℤ) rawFirstVector) at h
  rw [rawFirstVector_coordinate] at h
  calc
    _ = delta.map (1, 0) := h
    _ = ((2 : ℤ), (0 : ℤ)) := by norm_num [delta]
    _ = (2 : ℤ) • exteriorPower.oneEquiv ℤ (ℤ × ℤ) rawFirstVector := by
      rw [rawFirstVector_coordinate]
      norm_num [smul_eq_mul]
    _ = exteriorPower.oneEquiv ℤ (ℤ × ℤ) ((2 : ℤ) • rawFirstVector) :=
      ((exteriorPower.oneEquiv ℤ (ℤ × ℤ)).map_smul _ _).symm

/-- Quotienting the computed stage differential gives the actual grade-one differential. -/
private lemma raw_first_grade_map :
    delta.gradeMap 1 1
        (Submodule.Quotient.mk (p := nextStage ℤ ℤ ℤ 1 1) rawFirstStage : G 1) =
      (2 : ℤ) • (Submodule.Quotient.mk (p := nextStage ℤ ℤ ℤ 1 1) rawFirstStage : G 1) := by
  rw [FirstSummandMap.gradeMap_mk, raw_first_stage_map]
  exact (Submodule.mkQ (nextStage ℤ ℤ ℤ 1 1)).map_smul _ _

/-- The original first-layer homology class is the projection of the literal first-vector class. -/
private lemma raw_homology_one_from_first :
    rawHomologyClass 1 =
      ((gradedComplex 1).pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ (gradedComplex 1)).inv).hom
        (Submodule.Quotient.mk (p := nextStage ℤ ℤ ℤ 1 1) rawFirstStage : G 1) := by
  rw [raw_first_stage_quotient]
  rfl

/-- The literal first vector gives the same nonzero two-torsion class and original readout one. -/
private lemma raw_first_homology_facts :
    let z :=
      ((gradedComplex 1).pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ (gradedComplex 1)).inv).hom
        (Submodule.Quotient.mk (p := nextStage ℤ ℤ ℤ 1 1) rawFirstStage : G 1)
    (homologyZModIso 1).hom.hom z = 1 ∧ z ≠ 0 ∧ (2 : ℤ) • z = 0 := by
  simpa only [raw_homology_one_from_first] using
    (show (homologyZModIso 1).hom.hom (rawHomologyClass 1) = 1 ∧
      rawHomologyClass 1 ≠ 0 ∧ (2 : ℤ) • rawHomologyClass 1 = 0 from
      ⟨rawHomologyClass_read 1, rawHomologyClass_nonzero 1, rawHomologyClass_two 1⟩)

example : filtration ℤ ℤ ℤ 1 0 = ⊤ ∧ filtration ℤ ℤ ℤ 1 2 = ⊥ :=
  ⟨filtration_zero ℤ ℤ ℤ 1, filtration_eq_bot ℤ ℤ ℤ 1 2 (by decide)⟩

/-- Stage differentials are restrictions of the actual exterior map, and grade differentials
are the original adjacent-stage quotient maps. -/
example (q : Fin 2) (x : filtration ℤ ℤ ℤ 1 q.val) :
    (((stageComplex q.val).d 1 0).hom x : V) = (totalComplex.d 1 0).hom (x : V) ∧
    ((gradedComplex q).d 1 0).hom (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (delta.stageMap 1 q.val x) := by
  constructor
  · rfl
  · exact delta.gradeMap_mk 1 q.val x

example : delta.map (0, 1) = (1, 2) ∧ delta.offDiagonal 1 = 1 := by
  constructor
  · norm_num [delta]
  · change 2 * 0 + 1 = 1
    norm_num

example : coordinate 0 (delta.gradeMap 1 0 (mixedUnit 0)) = 2 ∧
    coordinate 1 (delta.gradeMap 1 1 (mixedUnit 1)) = 2 := by
  constructor <;> rw [coordinate_gradeMap, coordinate_mixedUnit, mul_one]

/-- Both actual grade complexes have homology ZMod 2, with nonzero mixed unit classes killed by two. -/
example : rawHomologyClass 0 ≠ 0 ∧ rawHomologyClass 1 ≠ 0 ∧
    (2 : ℤ) • rawHomologyClass 0 = 0 ∧ (2 : ℤ) • rawHomologyClass 1 = 0 ∧
    (homologyZModIso 0).hom.hom (rawHomologyClass 0) = 1 ∧
    (homologyZModIso 1).hom.hom (rawHomologyClass 1) = 1 :=
  ⟨rawHomologyClass_nonzero 0, rawHomologyClass_nonzero 1,
    rawHomologyClass_two 0, rawHomologyClass_two 1, rawHomologyClass_read 0, rawHomologyClass_read 1⟩

end MathlibExtTest.TriangularGradedHomologyZModTwo
