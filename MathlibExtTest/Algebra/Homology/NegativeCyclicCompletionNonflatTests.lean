/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExtTest.Algebra.Homology.NegativeCyclicCompletionFixture

/-!
# Nonflat product and native holim readouts

The polynomial F₂[T] module over ℤ is nonflat. Its actual mixed differential
has nonzero incoming values. An everywhere-supported cycle retains its
polynomial entry at arbitrarily late native holim coordinates, and the
nonidentity coefficient substitution changes the same readout to T²+T.
The Milnor sequences retain their concrete lim¹ term; the fixture supplies
neither a homology-limit isomorphism nor a vanished derived-limit premise.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic
open MathlibExtTest.NegativeCyclicCompletionFixture

namespace MathlibExtTest.NegativeCyclicCompletionNonflatTests

private abbrev M := model torsion
private abbrev g := fullMap coefficient
private abbrev f := mixedMap coefficient
private abbrev hg := fullMap_normalized coefficient
private abbrev x := everywhere torsion (Polynomial.X : polynomial)

private def readHolim (n : ℤ) (i : ℕ) :
    (HomotopyCompletion.holim M).X n ⟶ pair torsion :=
  CochainComplex.sequentialHomotopyLimitFirst (ColumnTower.tower M) n ≫
    (Pi.π (fun k : ℕ => (ColumnTower.tower M).obj (op k)) (i + 1)).f n ≫
    ModuleCat.ofHom (LinearMap.proj ⟨i, Nat.lt_succ_self i⟩)

private theorem readHolim_comparison (n : ℤ) (i : ℕ) (y : M.complex.X n) :
    readHolim n i ((HomotopyCompletion.comparison M).f n y) = y i := by
  have h := HomotopyCompletion.comparison_first_projection M n (i + 1)
  have hv := ConcreteCategory.congr_hom h y
  exact congrArg (fun z => z ⟨i, Nat.lt_succ_self i⟩) hv

example : ¬ Module.Flat ℤ polynomial := polynomial_nonflat

example : coefficient ≠ 𝟙 torsion := coefficient_not_identity

example : tau torsion ((0, 1) : pair torsion) = (1, 0) := rfl

example : tau torsion ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom h ((0, 1) : pair torsion)
  have ha := congrArg Prod.fst hv
  norm_num [tau] at ha

example : (((M.complex.d 0 1) (incomingState torsion Polynomial.X)) 1).1 =
    (Polynomial.X : polynomial) :=
  incoming_read torsion Polynomial.X 0

example : (M.complex.d 0 1) (incomingState torsion Polynomial.X) ≠ 0 := by
  intro h
  have hr := congrArg (fun y => (y 1).1) h
  rw [incoming_read] at hr
  exact Polynomial.X_ne_zero hr

example : M.complex.d 0 1 x = 0 := everywhere_cycle torsion Polynomial.X 0

example : ∀ i : ℕ, x i ≠ 0 := by
  intro i h
  have hr := congrArg Prod.fst h
  exact Polynomial.X_ne_zero hr

example : ∀ k : ℕ, ∃ i : ℕ, k ≤ i ∧ x i ≠ 0 := by
  intro k
  refine ⟨k, le_refl k, ?_⟩
  intro h
  exact Polynomial.X_ne_zero (congrArg Prod.fst h)

example : QuasiIso (HomotopyCompletion.comparison M) := by infer_instance

example : (readHolim 0 100 ((HomotopyCompletion.comparison M).f 0 x)).1 =
    (Polynomial.X : polynomial) := by
  rw [readHolim_comparison]
  rfl

example : ((readHolim 0 100 ((HomotopyCompletion.comparison M).f 0 x)).1).coeff 1 = 1 := by
  rw [readHolim_comparison]
  simp [x, everywhere]

example : (CochainComplex.sequentialHomotopyLimitSecond (ColumnTower.tower M) 0)
    ((HomotopyCompletion.comparison M).f 0 x) = 0 :=
  ConcreteCategory.congr_hom (HomotopyCompletion.comparison_second M 0) x

private theorem actual_coefficient_read (n : ℤ) (i : ℕ) :
    (readHolim n i
      ((HomotopyCompletion.map M M f g hg).f n
        ((HomotopyCompletion.comparison M).f n x))).1 =
      (Polynomial.X : polynomial) ^ 2 + Polynomial.X := by
  have h := congrArg (fun φ => φ.f n)
    (HomotopyCompletion.comparison_naturality M M f g hg)
  have hv := ConcreteCategory.congr_hom h x
  rw [hv, readHolim_comparison]
  simp [g, fullMap, GradedMixedCochainModels.termMap, mixedMap, factorMap,
    pairMap, x, everywhere, coefficient, substitution]

example : ((readHolim 0 101
    ((HomotopyCompletion.map M M f g hg).f 0
      ((HomotopyCompletion.comparison M).f 0 x))).1).coeff 2 = 1 := by
  rw [actual_coefficient_read]
  norm_num

example :
    (readHolim 0 101 ((HomotopyCompletion.map M M f g hg).f 0
      ((HomotopyCompletion.comparison M).f 0 x))).1 ≠ Polynomial.X := by
  intro h
  have hr := congrArg (fun q : polynomial => q.coeff 2) h
  rw [actual_coefficient_read] at hr
  norm_num at hr

example :
    HomotopyCompletion.comparison M ≫ HomotopyCompletion.map M M f g hg =
      g ≫ HomotopyCompletion.comparison M :=
  HomotopyCompletion.comparison_naturality M M f g hg

example :
    homologyMap g (-2) ≫ (HomotopyCompletion.homologyIso M (-2)).hom =
      (HomotopyCompletion.homologyIso M (-2)).hom ≫
        homologyMap (HomotopyCompletion.map M M f g hg) (-2) :=
  HomotopyCompletion.homologyIso_hom_naturality M M f g hg (-2)

example :
    homologyMap (HomotopyCompletion.map M M f g hg) (-2) ≫
        (HomotopyCompletion.homologyIso M (-2)).inv =
      (HomotopyCompletion.homologyIso M (-2)).inv ≫ homologyMap g (-2) :=
  HomotopyCompletion.homologyIso_inv_naturality M M f g hg (-2)

example : (CompletionMilnor.sequence M 0).ShortExact :=
  CompletionMilnor.sequence_shortExact M 0

example : (CompletionMilnor.holimSequence M 0).ShortExact :=
  CompletionMilnor.holimSequence_shortExact M 0

example :
    (CompletionMilnor.sequence M 0).X₁ =
      sequentialLimOne (CompletionMilnor.precedingTower M 0) := rfl

example :
    CompletionMilnor.edge M 0 ≫
        limit.π (CompletionMilnor.currentTower M 0) (op 2) =
      homologyMap (FiniteColumns.projection M 2) 0 :=
  CompletionMilnor.edge_projection M 0 2

example :
    CompletionMilnor.edge M 0 ≫
        limMap (sequentialHomologyTowerMap (ColumnTower.map M M f g hg) 0) =
      homologyMap g 0 ≫ CompletionMilnor.edge M 0 :=
  CompletionMilnor.edge_naturality M M f g hg 0

example : (CompletionMilnor.holimSequenceMap M M f g hg 0).τ₂ =
    homologyMap (HomotopyCompletion.map M M f g hg) 0 :=
  CompletionMilnor.holimSequenceMap_middle M M f g hg 0

private abbrev E := CompletionDiagrams.homologyComparison
  (gradedFunctor (R := ℤ)) 0 diagram 0
private abbrev HF := CompletionDiagrams.holimFunctor
  (gradedFunctor (R := ℤ)) 0 diagram

example :
    homologyMap g 0 ≫ E.hom.app torsion =
      E.hom.app torsion ≫ homologyMap (HF.map coefficient) 0 :=
  E.hom.naturality coefficient

example :
    homologyMap (HF.map coefficient) 0 ≫ E.inv.app torsion =
      E.inv.app torsion ≫ homologyMap g 0 :=
  E.inv.naturality coefficient

example :
    ((CompletionDiagrams.milnorFunctor (gradedFunctor (R := ℤ)) 0 diagram 0).obj torsion).
      ShortExact :=
  CompletionDiagrams.milnorFunctor_shortExact (gradedFunctor (R := ℤ)) 0 diagram 0 torsion

example :
    ((CompletionDiagrams.milnorFunctor (gradedFunctor (R := ℤ)) 0 diagram 0).map coefficient).τ₂ =
      homologyMap g 0 :=
  CompletionDiagrams.milnorFunctor_map_middle (gradedFunctor (R := ℤ)) 0 diagram 0 coefficient

end MathlibExtTest.NegativeCyclicCompletionNonflatTests
