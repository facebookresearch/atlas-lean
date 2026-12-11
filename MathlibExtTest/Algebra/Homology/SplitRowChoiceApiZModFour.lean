/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.SplitRowLiftingZModFour
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingHomotopy
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitRowLiftChoice

/-!
# Actual homology conditions for the split-row choice APIs

The shear of the original native `ZMod 4` complex acts as the identity on
cycles, so it has the same original homology map as the identity. The general
split-complex criterion gives a homotopy, and the source-projective zero-homology
criterion gives a null homotopy of their difference.

The original scalar `2` counterexample has different homology. Its two lifts
still have the same coefficient composite, so that coefficient map cannot be
monic on all original homology objects. This exercises the actual hypothesis
needed for relative choice independence.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SplitRowLiftingZModFour

namespace SplitRowChoiceApiZModFour

private abbrev R := ZMod 4
private abbrev C := ModuleCat R
private abbrev K := Data.complex

/-- The maps compared by the criterion are genuinely distinct. -/
theorem shear_ne_identity : Data.shear ≠ 𝟙 K := by
  intro h
  apply SplitRowLiftingZModFour.requestedMap_ne_coefficientComplexMap
  change Data.shear ≫ Data.coefficientMap = Data.coefficientMap
  rw [h, Category.id_comp]

private theorem shear_cycles_identity (i : ℕ) :
    cyclesMap Data.shear i = 𝟙 (K.cycles i) := by
  apply (cancel_mono (K.iCycles i)).1
  rw [cyclesMap_i, Category.id_comp]
  cases i with
  | zero =>
      ext y
      have hy : ((K.iCycles 0).hom y).1 = 0 := by
        have h := congrArg (fun f : K.cycles 0 ⟶ K.X 1 => f.hom y) (K.iCycles_d 0 1)
        exact h
      change (((K.iCycles 0).hom y).1,
        ((K.iCycles 0).hom y).2 + ((K.iCycles 0).hom y).1) = (K.iCycles 0).hom y
      apply Prod.ext
      · rfl
      · rw [hy, add_zero]
  | succ i =>
      cases i with
      | zero =>
          change K.iCycles 1 ≫ 𝟙 (K.X 1) = K.iCycles 1
          exact Category.comp_id _
      | succ i => exact (isZero_zero C).eq_of_tgt _ _

/-- The equality is earned from the actual cycles and native homology quotient. -/
theorem shear_homology_identity (i : ℕ) :
    homologyMap Data.shear i = homologyMap (𝟙 K) i := by
  apply (cancel_epi (K.homologyπ i)).1
  rw [homologyπ_naturality Data.shear i, homologyπ_naturality (𝟙 K) i,
    shear_cycles_identity i]
  simp

/-- The corrected general criterion applies to the actual, distinct shear maps. -/
theorem shear_homotopy_by_homology_criterion : Nonempty (Homotopy Data.shear (𝟙 K)) :=
  ⟨Data.splitting.homotopyOfHomologyEq Data.splitting Data.shear (𝟙 K)
    shear_homology_identity⟩

/-- The corrected zero-homology criterion applies with source homology
projectivity derived from the actual splitting and projective terms. -/
theorem shear_difference_null_by_zero_homology : Nonempty (Homotopy (Data.shear - 𝟙 K) 0) := by
  letI : ∀ i : ℕ, Projective (K.X i) := Data.projectiveTerm
  letI : ∀ i : ℕ, Projective (K.homology i) := fun i =>
    (show Retract (K.homology i) (K.X i) from
      { i := Data.splitting.homologyInclusion.f i
        r := Data.splitting.homologyProjection.f i
        retract := by
          simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
            congrArg (fun f : homologyZeroComplex K ⟶ homologyZeroComplex K => f.f i)
              Data.splitting.homologyInclusion_homologyProjection }).projective
  refine ⟨Data.splitting.nullHomotopyOfHomologyZero (Data.shear - 𝟙 K) ?_⟩
  intro i
  rw [homologyMap_sub, shear_homology_identity, sub_self]

/-- The original erased scalar pair does not satisfy the homology-equality
hypothesis, despite its equal coefficient composites. -/
theorem shifted_shear_homology_not_equal :
    ¬ ∀ i : ℕ, homologyMap (Data.shear + Data.erasedScalar) i = homologyMap Data.shear i := by
  intro h
  have hh := Data.splitting.homotopyOfHomologyEq Data.splitting
    (Data.shear + Data.erasedScalar) Data.shear h
  exact SplitRowLiftingZModFour.shiftedShearMap_not_homotopic ⟨hh⟩

/-- The actual quotient map fails the monic-homology condition required by
the relative comparison theorem. Epimorphism data cannot replace it. -/
theorem coefficient_homology_not_all_monic :
    ¬ ∀ i : ℕ, Mono (homologyMap Data.coefficientMap i) := by
  intro h
  letI : ∀ i : ℕ, Mono (homologyMap Data.coefficientMap i) := h
  have hc : (Data.shear + Data.erasedScalar) ≫ Data.coefficientMap =
      Data.shear ≫ Data.coefficientMap :=
    SplitRowLiftingZModFour.shiftedShearMap_factorization.trans
      SplitRowLiftingZModFour.shearMap_factorization.symm
  have hh := Data.splitting.homotopyOfSameComposite Data.splitting Data.coefficientMap
    (Data.shear + Data.erasedScalar) Data.shear hc
  exact SplitRowLiftingZModFour.shiftedShearMap_not_homotopic ⟨hh⟩

end SplitRowChoiceApiZModFour
