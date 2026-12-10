/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.PairZeroCyclesComplexComparison
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# A three-term pair-resolution client over ZMod 3

The original complex is F → F → F with differentials zero and twice
the identity. Its successor has differential minus two, which is one.
The graph, quotient and actual native cycles detect both this sign and
the nonidentity coefficient map given by twice the identity. The zeroth-cycle
element of the term in resolution degree one has actual outgoing resolution
value two.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

namespace MathlibExtTest.PairInjectiveResolutionZModThree

abbrev F := ZMod 3
abbrev M : ModuleCat F := ModuleCat.of F F

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

def term : ℕ → ModuleCat F
  | 0 => M
  | 1 => M
  | 2 => M
  | _ => 0

def differential : (n : ℕ) → term n ⟶ term (n + 1)
  | 1 => (2 : F) • 𝟙 M
  | _ => 0

def V : CochainComplex (ModuleCat F) ℕ :=
  CochainComplex.of term differential (by
    intro n
    cases n with
    | zero => simp [differential]
    | succ n => cases n <;> simp [differential])

theorem V_term_three : V.X 3 = 0 := rfl

theorem V_d_zero_one : V.d 0 1 = 0 := by
  simp [V, CochainComplex.of_d, differential]

theorem V_d_one_two : V.d 1 2 = (2 : F) • 𝟙 M := by
  simp [V, CochainComplex.of_d, differential]

theorem V_d_one_two_one : V.d 1 2 (1 : F) = 2 := by
  rw [V_d_one_two]
  norm_num

def coefficient : V ⟶ V := CochainComplex.ofHom
  (fun n => (2 : F) • 𝟙 (V.X n)) (by intro n; simp)

theorem coefficient_f_apply (n : ℕ) (x : V.X n) :
    coefficient.f n x = (2 : F) • x := rfl

theorem coefficient_f_zero_one : coefficient.f 0 (1 : F) = 2 := by
  rw [coefficient_f_apply]
  norm_num

theorem coefficient_f_one_one : coefficient.f 1 (1 : F) = 2 := by
  rw [coefficient_f_apply]
  norm_num

theorem coefficient_ne_identity : coefficient ≠ 𝟙 V := by
  intro h
  have hv := congrArg (fun f : V ⟶ V => f.f 0 (1 : F)) h
  rw [coefficient_f_zero_one] at hv
  norm_num at hv

theorem graph_one :
    (injectivePairComplexInclusion V).f 1 (1 : F) = (1, 2) := by
  rw [injectivePairComplexInclusion_apply, V_d_one_two_one]

theorem pair_outgoing_one :
    (injectivePairComplex V).d 0 1 ((0, 1) : F × F) = (1, 0) := by
  rfl

theorem quotient_one_one :
    (injectivePairComplexQuotient V).f 1 ((1, 1) : F × F) = 2 := by
  rw [injectivePairComplexQuotient_apply, V_d_one_two_one]
  norm_num

theorem graph_quotient_zero :
    (injectivePairComplexQuotient V).f 1
      ((injectivePairComplexInclusion V).f 1 (1 : F)) = 0 := by
  simpa using ConcreteCategory.congr_hom
    (congrArg (fun f => f.f 1) (injectivePairComplexInclusion_quotient V)) (1 : F)

theorem successor_d_zero_one :
    (successorComplex V).d 0 1 (1 : F) = 1 := by
  simp only [successorComplex, CochainComplex.of_d]
  change -(V.d 1 2 (1 : F)) = 1
  rw [V_d_one_two_one]
  norm_num

theorem successor_sign_detected :
    (successorComplex V).d 0 1 (1 : F) ≠ V.d 1 2 (1 : F) := by
  rw [successor_d_zero_one, V_d_one_two_one]
  norm_num

theorem pair_coefficient_one_one :
    ((injectivePairFunctor (R := F)).map coefficient).f 1 ((1, 1) : F × F) =
      (2, 2) := by
  rw [injectivePairFunctor_map_f_apply, coefficient_f_apply, coefficient_f_apply]
  norm_num

theorem graph_after_coefficient :
    (injectivePairComplexInclusion V).f 1 (coefficient.f 1 (1 : F)) = (2, 1) := by
  rw [coefficient_f_one_one, injectivePairComplexInclusion_apply, V_d_one_two]
  norm_num

theorem coefficient_after_graph :
    ((injectivePairFunctor (R := F)).map coefficient).f 1
      ((injectivePairComplexInclusion V).f 1 (1 : F)) = (2, 1) := by
  have h := (injectivePairFunctorUnit (R := F)).naturality coefficient
  have h₁ := ConcreteCategory.congr_hom (congrArg (fun f => f.f 1) h) (1 : F)
  have he : (injectivePairComplexInclusion V).f 1 (coefficient.f 1 (1 : F)) =
      ((injectivePairFunctor (R := F)).map coefficient).f 1
        ((injectivePairComplexInclusion V).f 1 (1 : F)) := by
    simpa using h₁
  rw [← he]
  exact graph_after_coefficient

theorem quotient_after_coefficient :
    (injectivePairComplexQuotient V).f 1
      (((injectivePairFunctor (R := F)).map coefficient).f 1 ((1, 1) : F × F)) = 1 := by
  rw [pair_coefficient_one_one, injectivePairComplexQuotient_apply, V_d_one_two]
  norm_num

theorem coefficient_after_quotient :
    ((successorFunctor (R := F)).map coefficient).f 1
      ((injectivePairComplexQuotient V).f 1 ((1, 1) : F × F)) = 1 := by
  have h := (injectivePairFunctorQuotient (R := F)).naturality coefficient
  have h₁ := ConcreteCategory.congr_hom (congrArg (fun f => f.f 1) h)
    ((1, 1) : F × F)
  have he : (injectivePairComplexQuotient V).f 1
      (((injectivePairFunctor (R := F)).map coefficient).f 1 ((1, 1) : F × F)) =
      ((successorFunctor (R := F)).map coefficient).f 1
        ((injectivePairComplexQuotient V).f 1 ((1, 1) : F × F)) := by
    simpa using h₁
  rw [← he]
  exact quotient_after_coefficient

def pairCycleOne : (injectivePairComplex V).cycles 0 := (zeroCyclesPairIso V).inv (1 : F)

theorem pair_cycle_chart_one : (zeroCyclesPairIso V).hom pairCycleOne = 1 := by
  simpa [pairCycleOne] using ConcreteCategory.congr_hom (zeroCyclesPairIso V).inv_hom_id
    (1 : F)

theorem pair_cycles_coefficient_value :
    (zeroCyclesPairIso V).hom
      ((zeroCyclesFunctor (R := F)).map ((injectivePairFunctor (R := F)).map coefficient)
        pairCycleOne) = 2 := by
  have h := ConcreteCategory.congr_hom (zeroCyclesPairIso_naturality coefficient) pairCycleOne
  simpa only [CategoryTheory.comp_apply, pair_cycle_chart_one, coefficient_f_zero_one] using h

theorem pair_cycles_coefficient_changes_value :
    (zeroCyclesPairIso V).hom
      ((zeroCyclesFunctor (R := F)).map ((injectivePairFunctor (R := F)).map coefficient)
        pairCycleOne) ≠ (zeroCyclesPairIso V).hom pairCycleOne := by
  rw [pair_cycles_coefficient_value, pair_cycle_chart_one]
  norm_num

def resolutionCycleOne : (zeroCyclesFunctor (R := F)).obj ((pairResolutionComplex V).X 1) :=
  (zeroCyclesResolutionTermIso V 1).inv (1 : F)

theorem resolution_cycle_chart_one :
    (zeroCyclesResolutionTermIso V 1).hom resolutionCycleOne = 1 := by
  simpa [resolutionCycleOne] using ConcreteCategory.congr_hom
    (zeroCyclesResolutionTermIso V 1).inv_hom_id (1 : F)

theorem resolution_differential_cycle_value :
    (zeroCyclesResolutionTermIso V 2).hom
      ((zeroCyclesFunctor (R := F)).map ((pairResolutionComplex V).d 1 2)
        resolutionCycleOne) = 2 := by
  have hphase : (2 : ℤ).negOnePow = 1 := by
    change (0 + 1 + 1 : ℤ).negOnePow = 1
    rw [Int.negOnePow_succ, Int.negOnePow_succ, Int.negOnePow_zero, neg_neg]
  have h := ConcreteCategory.congr_hom (zeroCyclesResolutionTermIso_d V 1)
    resolutionCycleOne
  simpa only [CategoryTheory.comp_apply, resolution_cycle_chart_one, hphase,
    one_smul, V_d_one_two_one] using h

theorem resolution_coefficient_cycle_value :
    (zeroCyclesResolutionTermIso V 1).hom
      ((zeroCyclesFunctor (R := F)).map (((pairResolutionFunctor (R := F)).map coefficient).f 1)
        resolutionCycleOne) = 2 := by
  have h := ConcreteCategory.congr_hom (zeroCyclesResolutionTermIso_naturality coefficient 1)
    resolutionCycleOne
  simpa only [CategoryTheory.comp_apply, resolution_cycle_chart_one, coefficient_f_one_one] using h

theorem native_injective_resolution_unit_value :
    ((pairInjectiveResolution V).ι.f 0).f 1 (1 : F) = (1, 2) := by
  change ((pairResolutionUnit V).f 0).f 1 (1 : F) = (1, 2)
  rw [pairResolutionUnit_f_zero]
  exact graph_one

end MathlibExtTest.PairInjectiveResolutionZModThree
