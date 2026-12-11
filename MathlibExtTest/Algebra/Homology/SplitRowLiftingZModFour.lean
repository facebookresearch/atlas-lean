/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitRowLifting
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Abel

/-!
# A split-row lift with genuinely nonflat coefficients

Over `ZMod 4`, the native complex has terms `R × R`, `R`, and zero, with
differential the first projection. The reverse inclusion gives an actual
splitting. Coefficient reduction to `ZMod 2` is epic on terms and cycles, but
has no linear section and its coefficient module is not flat.

The general lift is tested on the second-coordinate cycle. Its coefficient
readback is nonzero. Multiplication by the nonunit `2` gives a nonzero map of
the source complex whose coefficient image is zero, so it cannot satisfy the
same lifting equation. No class is defined through an inverse comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped BigOperators

namespace SplitRowLiftingZModFour

private abbrev R := ZMod 4
private abbrev S := ZMod 2
private abbrev C := ModuleCat R

private def coefficientMap : R →+* S := ZMod.castHom (by decide : 2 ∣ 4) S

local instance : Module R S := Module.compHom S coefficientMap

private lemma coefficient_smul (r : R) (x : S) : r • x = coefficientMap r * x := rfl

private def coefficientLinear : R →ₗ[R] S where
  toFun := coefficientMap
  map_add' := coefficientMap.map_add
  map_smul' r x := by
    change coefficientMap (r * x) = coefficientMap r * coefficientMap x
    exact coefficientMap.map_mul r x

private lemma coefficient_surjective : Function.Surjective coefficientMap :=
  ZMod.castHom_surjective (by decide : 2 ∣ 4)

private lemma coefficient_two : coefficientMap (2 : R) = 0 := by norm_num

private lemma two_annihilator_maps_to_zero (r : R) (h : (2 : R) * r = 0) :
    coefficientMap r = 0 := by
  fin_cases r <;> norm_num [coefficientMap] at *

/-- The actual coefficient ring has a nonzero square-zero element. -/
theorem two_nonzero_square_zero : (2 : R) ≠ 0 ∧ (2 : R) * 2 = 0 := by norm_num

/-- The coefficient erased by reduction is a nonunit. -/
theorem two_not_unit : ¬ IsUnit (2 : R) := by
  intro h
  have h2 : (2 : R) * 2 = 0 := by norm_num
  have hz : (2 : R) = 0 := (h.mul_left_eq_zero).mp h2
  norm_num at hz

/-- The quotient coefficients are genuinely nonflat over the source ring.
The relation `2 • 1 = 0` cannot be a trivial relation. -/
theorem coefficient_not_flat : ¬ Module.Flat R S := by
  intro h
  letI : Module.Flat R S := h
  have hrel : ∑ i : Fin 1, (2 : R) • (1 : S) = 0 := by
    norm_num [coefficient_smul, coefficient_two]
  obtain ⟨k, a, y, hx, ha⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
      (f := fun _ : Fin 1 => (2 : R)) (x := fun _ : Fin 1 => (1 : S)) hrel
  have hzero (j : Fin k) : a 0 j • y j = 0 := by
    have hj : (2 : R) * a 0 j = 0 := by simpa using ha j
    rw [coefficient_smul, two_annihilator_maps_to_zero _ hj, zero_mul]
  have h1 := hx (0 : Fin 1)
  simp only [hzero, Finset.sum_const_zero] at h1
  norm_num at h1

/-- The actual coefficient epimorphism has no linear section. -/
theorem coefficientLinear_no_section :
    ¬ ∃ g : S →ₗ[R] R, coefficientLinear.comp g = LinearMap.id := by
  rintro ⟨g, hg⟩
  have h2 : (2 : R) * g 1 = 0 := by
    calc
      _ = (2 : R) • g (1 : S) := rfl
      _ = g ((2 : R) • (1 : S)) := (g.map_smul _ _).symm
      _ = g 0 := by rw [coefficient_smul, coefficient_two, zero_mul]
      _ = 0 := g.map_zero
  have hz := two_annihilator_maps_to_zero (g 1) h2
  have h1 := congrArg (fun f : S →ₗ[R] S => f 1) hg
  change coefficientMap (g 1) = 1 at h1
  rw [hz] at h1
  norm_num at h1

private def terms (A : Type) [AddCommGroup A] [Module R A] : ℕ → C
  | 0 => ModuleCat.of R (A × A)
  | 1 => ModuleCat.of R A
  | _ + 2 => 0

private def differential (A : Type) [AddCommGroup A] [Module R A] :
    ∀ n : ℕ, terms A n ⟶ terms A (n + 1)
  | 0 => ModuleCat.ofHom (LinearMap.fst R A A)
  | _ + 1 => 0

private def pairComplex (A : Type) [AddCommGroup A] [Module R A] : CochainComplex C ℕ :=
  CochainComplex.of (terms A) (differential A) (by
    intro n
    cases n <;> simp [differential])

private def reverse (A : Type) [AddCommGroup A] [Module R A] :
    ∀ i j : ℕ, terms A i ⟶ terms A j
  | 1, 0 => ModuleCat.ofHom
      ((LinearMap.id : A →ₗ[R] A).prod (0 : A →ₗ[R] A))
  | _, _ => 0

private def pairSplitting (A : Type) [AddCommGroup A] [Module R A] :
    HomologicalComplex.Splitting (pairComplex A) where
  hom := reverse A
  zero i j hij := by
    cases i with
    | zero => rfl
    | succ i =>
        cases i with
        | zero =>
            cases j with
            | zero => exact (hij (by simp)).elim
            | succ j => rfl
        | succ i => rfl
  d_h_d i j := by
    cases i with
    | zero =>
        cases j with
        | zero => simp [pairComplex, CochainComplex.of.d, differential]
        | succ j =>
            cases j with
            | zero =>
                simp only [pairComplex, CochainComplex.of_d, differential, reverse]
                ext x
                rfl
            | succ j => simp [pairComplex, CochainComplex.of.d, differential]
    | succ i => simp [pairComplex, CochainComplex.of.d, differential]

private abbrev sourceComplex := pairComplex R
private abbrev targetComplex := pairComplex S

private def coefficients : ∀ n : ℕ, sourceComplex.X n ⟶ targetComplex.X n
  | 0 => ModuleCat.ofHom (coefficientLinear.prodMap coefficientLinear)
  | 1 => ModuleCat.ofHom coefficientLinear
  | _ + 2 => 0

private def coefficientComplexMap : sourceComplex ⟶ targetComplex :=
  CochainComplex.ofHom coefficients (by
    intro n
    cases n with
    | zero =>
        simp only [pairComplex, CochainComplex.of_d, differential, coefficients]
        ext x
        rfl
    | succ n => simp [pairComplex, CochainComplex.of_d, differential, coefficients])

private def shearComponents : ∀ n : ℕ, sourceComplex.X n ⟶ sourceComplex.X n
  | 0 => ModuleCat.ofHom ((LinearMap.fst R R R).prod
      ((LinearMap.snd R R R) + (LinearMap.fst R R R)))
  | 1 => 𝟙 (ModuleCat.of R R)
  | _ + 2 => 0

private def shearMap : sourceComplex ⟶ sourceComplex :=
  CochainComplex.ofHom shearComponents (by
    intro n
    cases n with
    | zero =>
        simp only [pairComplex, CochainComplex.of_d, differential, shearComponents]
        ext x
        rfl
    | succ n => simp [pairComplex, CochainComplex.of_d, differential, shearComponents])

private def requestedMap : sourceComplex ⟶ targetComplex := shearMap ≫ coefficientComplexMap

private instance source_projective (n : ℕ) : Projective (sourceComplex.X n) := by
  cases n with
  | zero =>
      change Projective (ModuleCat.of R (R × R))
      infer_instance
  | succ n =>
      cases n with
      | zero =>
          change Projective (ModuleCat.of R R)
          infer_instance
      | succ n =>
          change Projective (0 : C)
          infer_instance

private instance coefficient_epi (n : ℕ) : Epi (coefficientComplexMap.f n) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  cases n with
  | zero =>
      intro y
      obtain ⟨a, ha⟩ := coefficient_surjective y.1
      obtain ⟨b, hb⟩ := coefficient_surjective y.2
      exact ⟨(a, b), Prod.ext ha hb⟩
  | succ n =>
      cases n with
      | zero => exact coefficient_surjective
      | succ n =>
          intro y
          exact ⟨0, Subsingleton.elim _ _⟩

private def cycleZeroLift (A : Type) [AddCommGroup A] [Module R A] :
    ModuleCat.of R A ⟶ (pairComplex A).cycles 0 :=
  (pairComplex A).liftCycles (i := 0)
    (ModuleCat.ofHom ((0 : A →ₗ[R] A).prod (LinearMap.id : A →ₗ[R] A)))
    1 (by simp) (by
      simp only [pairComplex, CochainComplex.of_d, differential]
      ext x
      rfl)

private lemma cycleZeroLift_i (A : Type) [AddCommGroup A] [Module R A] :
    cycleZeroLift A ≫ (pairComplex A).iCycles 0 =
      ModuleCat.ofHom ((0 : A →ₗ[R] A).prod (LinearMap.id : A →ₗ[R] A)) :=
  (pairComplex A).liftCycles_i _ _ _ _

private lemma cycleZeroLift_apply_i (A : Type) [AddCommGroup A] [Module R A] (x : A) :
    ((pairComplex A).iCycles 0).hom ((cycleZeroLift A).hom x) = (0, x) :=
  congrArg (fun f : ModuleCat.of R A ⟶ (pairComplex A).X 0 => f.hom x) (cycleZeroLift_i A)

private def cycleOneLift (A : Type) [AddCommGroup A] [Module R A] :
    ModuleCat.of R A ⟶ (pairComplex A).cycles 1 :=
  (pairComplex A).liftCycles (i := 1) (𝟙 (ModuleCat.of R A)) 2 (by simp) (by
    simp [pairComplex, CochainComplex.of_d, differential])

private lemma cycleOneLift_i (A : Type) [AddCommGroup A] [Module R A] :
    cycleOneLift A ≫ (pairComplex A).iCycles 1 = 𝟙 (ModuleCat.of R A) :=
  (pairComplex A).liftCycles_i _ _ _ _

private lemma cycleOneLift_apply_i (A : Type) [AddCommGroup A] [Module R A] (x : A) :
    ((pairComplex A).iCycles 1).hom ((cycleOneLift A).hom x) = x :=
  congrArg (fun f : ModuleCat.of R A ⟶ (pairComplex A).X 1 => f.hom x) (cycleOneLift_i A)

private lemma cyclesMap_apply_i (n : ℕ) (x : sourceComplex.cycles n) :
    (targetComplex.iCycles n).hom ((cyclesMap coefficientComplexMap n).hom x) =
      (coefficientComplexMap.f n).hom ((sourceComplex.iCycles n).hom x) :=
  congrArg (fun f : sourceComplex.cycles n ⟶ targetComplex.X n => f.hom x)
    (cyclesMap_i coefficientComplexMap n)

private instance coefficient_cycles_epi (n : ℕ) : Epi (cyclesMap coefficientComplexMap n) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro y
  cases n with
  | zero =>
      have hy : ((targetComplex.iCycles 0).hom y).1 = 0 := by
        have h := congrArg (fun f : targetComplex.cycles 0 ⟶ targetComplex.X 1 => f.hom y)
          (targetComplex.iCycles_d 0 1)
        exact h
      obtain ⟨x, hx⟩ := coefficient_surjective ((targetComplex.iCycles 0).hom y).2
      refine ⟨(cycleZeroLift R).hom x, ?_⟩
      apply (ModuleCat.mono_iff_injective (targetComplex.iCycles 0)).mp inferInstance
      rw [cyclesMap_apply_i, cycleZeroLift_apply_i]
      change (coefficientMap 0, coefficientMap x) = (targetComplex.iCycles 0).hom y
      exact Prod.ext (by simpa using hy.symm) hx
  | succ n =>
      cases n with
      | zero =>
          obtain ⟨x, hx⟩ := coefficient_surjective ((targetComplex.iCycles 1).hom y)
          refine ⟨(cycleOneLift R).hom x, ?_⟩
          apply (ModuleCat.mono_iff_injective (targetComplex.iCycles 1)).mp inferInstance
          rw [cyclesMap_apply_i, cycleOneLift_apply_i]
          exact hx
      | succ n =>
          refine ⟨0, ?_⟩
          apply (ModuleCat.mono_iff_injective (targetComplex.iCycles (n + 2))).mp inferInstance
          exact Subsingleton.elim _ _

private def basisCycle : sourceComplex.X 0 := (0, 1)

/-- The differential is nonzero on the first coordinate. -/
theorem differential_first_coordinate :
    (sourceComplex.d 0 1).hom (1, 0) = 1 := by rfl

/-- The tested second-coordinate vector is an actual cycle. -/
theorem basisCycle_is_cycle : (sourceComplex.d 0 1).hom basisCycle = 0 := by rfl

/-- No incoming differential can produce the tested nonzero vector. -/
theorem basisCycle_not_boundary (i : ℕ) (x : sourceComplex.X i) :
    (sourceComplex.d i 0).hom x ≠ basisCycle := by
  have hd : sourceComplex.d i 0 = 0 := by
    simp [pairComplex, CochainComplex.of.d]
  rw [hd]
  intro h
  have h1 := congrArg Prod.snd h
  norm_num [basisCycle] at h1

/-- Coefficient reduction reads the actual nonzero second-coordinate cycle. -/
theorem coefficient_cycle_readback :
    (coefficientComplexMap.f 0).hom basisCycle = (0, 1) := by
  change (coefficientMap 0, coefficientMap 1) = (0, 1)
  simp

/-- The actual shear changes the first-coordinate input before coefficient
reduction; the requested map is not the coefficient map itself. -/
theorem requested_first_readback : (requestedMap.f 0).hom (1, 0) = (1, 1) := by
  change (coefficientMap 1, coefficientMap (0 + 1)) = (1, 1)
  simp

/-- The homology-coordinate input is retained by the requested map. -/
theorem requested_cycle_readback : (requestedMap.f 0).hom basisCycle = (0, 1) := by
  change (coefficientMap 0, coefficientMap (1 + 0)) = (0, 1)
  simp

/-- The nonzero requested map cannot be replaced by omitting the shear. -/
theorem requestedMap_ne_coefficientComplexMap : requestedMap ≠ coefficientComplexMap := by
  intro h
  have h0 := congrArg (fun f : sourceComplex ⟶ targetComplex => (f.f 0).hom (1, 0)) h
  rw [requested_first_readback] at h0
  have h1 := congrArg Prod.snd h0
  norm_num [coefficientComplexMap, coefficients, coefficientLinear] at h1

private def liftedMap : sourceComplex ⟶ sourceComplex :=
  (pairSplitting R).liftMap coefficientComplexMap requestedMap

/-- The termwise-projective source and its actual splitting suffice for the
general lifting theorem; homology projectivity is not a client hypothesis. -/
theorem liftedMap_factorization :
    liftedMap ≫ coefficientComplexMap = requestedMap :=
  (pairSplitting R).liftMap_comp coefficientComplexMap requestedMap

/-- The constructed lift reads `1` through the actual quotient map. -/
theorem lifted_cycle_readback :
    (coefficientComplexMap.f 0).hom ((liftedMap.f 0).hom basisCycle) = (0, 1) := by
  have h := congrArg (fun f : sourceComplex ⟶ targetComplex => (f.f 0).hom basisCycle)
    liftedMap_factorization
  exact h.trans requested_cycle_readback

/-- The same constructed lift retains the nonzero shear readout. -/
theorem lifted_first_readback :
    (coefficientComplexMap.f 0).hom ((liftedMap.f 0).hom (1, 0)) = (1, 1) := by
  have h := congrArg (fun f : sourceComplex ⟶ targetComplex => (f.f 0).hom (1, 0))
    liftedMap_factorization
  exact h.trans requested_first_readback

/-- The factorization forces the general lift to be nonzero. -/
theorem liftedMap_nonzero : liftedMap ≠ 0 := by
  intro h
  have hc := lifted_cycle_readback
  rw [h] at hc
  have h1 := congrArg Prod.snd hc
  norm_num at h1

private def wrongNonunitMap : sourceComplex ⟶ sourceComplex := (2 : R) • 𝟙 sourceComplex

/-- The nonunit coefficient defines a genuinely nonzero source map. -/
theorem wrongNonunitMap_nonzero : wrongNonunitMap ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : sourceComplex ⟶ sourceComplex => (f.f 0).hom basisCycle) h
  have h1 := congrArg Prod.snd h0
  norm_num [wrongNonunitMap, basisCycle, HomologicalComplex.smul_f_apply] at h1

/-- Reduction kills the nonunit scalar map, so dropping the correct
coefficient cannot preserve the required factorization. -/
theorem wrongNonunitMap_coefficient_zero : wrongNonunitMap ≫ coefficientComplexMap = 0 := by
  ext n
  cases n with
  | zero =>
      ext x
      change (coefficientMap ((2 : R) * x.1), coefficientMap ((2 : R) * x.2)) = (0, 0)
      simp [coefficient_two]
  | succ n =>
      cases n with
      | zero =>
          ext x
          change coefficientMap ((2 : R) * x) = 0
          simp [coefficient_two]
      | succ n =>
          simp [wrongNonunitMap, coefficientComplexMap, coefficients]

/-- The erased nonunit map is not the map returned by the lifting theorem. -/
theorem liftedMap_ne_wrongNonunitMap : liftedMap ≠ wrongNonunitMap := by
  intro h
  have hc := liftedMap_factorization
  rw [h, wrongNonunitMap_coefficient_zero] at hc
  have h0 := congrArg (fun f : sourceComplex ⟶ targetComplex => (f.f 0).hom basisCycle) hc
  rw [requested_cycle_readback] at h0
  have h1 := congrArg Prod.snd h0
  norm_num at h1

/-- The actual coefficient map of native complexes is nonsplit, although
it is epic on every term and every cycle object. -/
theorem coefficientComplexMap_no_section :
    ¬ ∃ g : targetComplex ⟶ sourceComplex, g ≫ coefficientComplexMap = 𝟙 targetComplex := by
  rintro ⟨g, hg⟩
  have h1 := congrArg (fun f : targetComplex ⟶ targetComplex => (f.f 1).hom) hg
  change coefficientLinear.comp (g.f 1).hom = LinearMap.id at h1
  exact coefficientLinear_no_section ⟨(g.f 1).hom, h1⟩

/-- The erased scalar map is not null-homotopic: the actual degree-zero
cycle reads the nonzero value `2`, and no differential enters that degree. -/
theorem wrongNonunitMap_not_nullHomotopic : ¬ Nonempty (Homotopy wrongNonunitMap 0) := by
  rintro ⟨h⟩
  have heq : wrongNonunitMap = Homotopy.nullHomotopicMap h.hom := by
    simpa only [sub_zero] using h.sub_eq_nullHomotopicMap
  have hd : (Homotopy.nullHomotopicMap h.hom).f 0 = sourceComplex.d 0 1 ≫ h.hom 1 0 :=
    Homotopy.nullHomotopicMap_f_of_not_rel_right
      (by simp : (ComplexShape.up ℕ).Rel 0 1) (by intro i; simp) h.hom
  have hp := congrArg (fun f : sourceComplex ⟶ sourceComplex => (f.f 0).hom basisCycle) heq
  rw [hd] at hp
  have hz : (sourceComplex.d 0 1 ≫ h.hom 1 0).hom basisCycle = 0 := by
    change (h.hom 1 0).hom ((sourceComplex.d 0 1).hom basisCycle) = 0
    rw [basisCycle_is_cycle, map_zero]
  rw [hz] at hp
  have h2 := congrArg Prod.snd hp
  norm_num [wrongNonunitMap, basisCycle, HomologicalComplex.smul_f_apply] at h2

/-- The explicit shear is one lift of the independently specified map. -/
theorem shearMap_factorization : shearMap ≫ coefficientComplexMap = requestedMap := rfl

/-- Adding the erased nonunit gives a second actual lift of the same map. -/
theorem shiftedShearMap_factorization :
    (shearMap + wrongNonunitMap) ≫ coefficientComplexMap = requestedMap := by
  rw [Preadditive.add_comp, wrongNonunitMap_coefficient_zero, add_zero]
  rfl

/-- Relative epimorphisms alone do not make the two actual lifts homotopic. -/
theorem shiftedShearMap_not_homotopic :
    ¬ Nonempty (Homotopy (shearMap + wrongNonunitMap) shearMap) := by
  rintro ⟨h⟩
  have h0 : Homotopy ((shearMap + wrongNonunitMap) - shearMap) 0 :=
    Homotopy.equivSubZero.toFun h
  have heq : (shearMap + wrongNonunitMap) - shearMap = wrongNonunitMap := by abel
  exact wrongNonunitMap_not_nullHomotopic
    ⟨(Homotopy.ofEq heq.symm).trans h0⟩

end SplitRowLiftingZModFour

/-! # Shared native data for the split-row regression clients -/

namespace SplitRowLiftingZModFour.Data

/-- The original native two-term complex over the ring with nilpotent `2`. -/
abbrev complex : CochainComplex (ModuleCat (ZMod 4)) ℕ :=
  SplitRowLiftingZModFour.sourceComplex

/-- The original reverse inclusion, with its proved splitting laws. -/
abbrev splitting : HomologicalComplex.Splitting complex :=
  SplitRowLiftingZModFour.pairSplitting (ZMod 4)

/-- The actual shear used in the original nonflat coefficient regression. -/
abbrev shear : complex ⟶ complex := SplitRowLiftingZModFour.shearMap

/-- The nonzero scalar map erased by the quotient coefficients. -/
abbrev erasedScalar : complex ⟶ complex := SplitRowLiftingZModFour.wrongNonunitMap

/-- The actual quotient ring homomorphism. -/
abbrev coefficientRingMap : ZMod 4 →+* ZMod 2 := SplitRowLiftingZModFour.coefficientMap

/-- The original quotient coefficient action, for tensor and restriction clients. -/
def coefficientModule : Module (ZMod 4) (ZMod 2) :=
  Module.compHom (ZMod 2) coefficientRingMap

/-- The same actual coefficient complex, with its original module dictionary. -/
abbrev coefficientComplex : CochainComplex (ModuleCat (ZMod 4)) ℕ :=
  SplitRowLiftingZModFour.targetComplex

/-- The original map on both coordinates and the degree-one term. -/
abbrev coefficientMap : complex ⟶ coefficientComplex :=
  SplitRowLiftingZModFour.coefficientComplexMap

/-- The original independently specified shear followed by reduction. -/
abbrev requestedMap : complex ⟶ coefficientComplex := SplitRowLiftingZModFour.requestedMap

/-- The actual nonboundary second-coordinate vector in degree zero. -/
abbrev basisCycle : complex.X 0 := SplitRowLiftingZModFour.basisCycle

/-- The original projectivity proof of every source term. -/
theorem projectiveTerm (n : ℕ) : CategoryTheory.Projective (complex.X n) :=
  SplitRowLiftingZModFour.source_projective n

end SplitRowLiftingZModFour.Data
