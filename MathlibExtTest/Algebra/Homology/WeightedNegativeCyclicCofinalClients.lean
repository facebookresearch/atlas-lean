/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalCompletionMilnor
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalUAdicTails
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalFunctorImageTails
public import MathlibExtTest.Algebra.Homology.NegativeCyclicCompletionFixture
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Cofinal polynomial columns with a nonzero mixed differential

The index shift n ↦ n+1 is initial by its adjunction with predecessor.
The polynomial torsion coefficient is nonflat over ℤ. Its everywhere
first-entry state is a cycle, and its cofinal finite projections retain
T at every closing coordinate. Substitution T ↦ T²+T changes the same
late coordinate. The incoming mixed differential remains nonzero.

The u-adic tail sequence is short exact and separated. Forgetting the
module structure gives a concrete mapped-column completion comparison.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic

namespace MathlibExtTest.WeightedNegativeCyclicCofinalClients

def successorIndex : ℕᵒᵖ ⥤ ℕᵒᵖ :=
  (show Monotone Nat.succ from fun _ _ h => Nat.succ_le_succ h).functor.op

private def predecessorIndex : ℕᵒᵖ ⥤ ℕᵒᵖ :=
  (show Monotone Nat.pred from fun _ _ h => Nat.pred_le_pred h).functor.op

private def shiftAdjunction : successorIndex ⊣ predecessorIndex where
  unit :=
    { app n := (homOfLE (show Nat.pred (Nat.succ n.unop) ≤ n.unop by simp)).op
      naturality _ _ _ := Subsingleton.elim _ _ }
  counit :=
    { app n := (homOfLE (show n.unop ≤ Nat.succ (Nat.pred n.unop) by omega)).op
      naturality _ _ _ := Subsingleton.elim _ _ }
  left_triangle_components _ := Subsingleton.elim _ _
  right_triangle_components _ := Subsingleton.elim _ _

instance successorIndex_initial : successorIndex.Initial :=
  Functor.initial_of_adjunction shiftAdjunction

abbrev P := NegativeCyclicCompletionFixture.polynomial
abbrev coefficientModule := NegativeCyclicCompletionFixture.torsion
abbrev M := NegativeCyclicCompletionFixture.model coefficientModule
abbrev A := CofinalColumnLimit.tower M successorIndex
abbrev completion := CofinalHomotopyCompletion.comparison M successorIndex
abbrev completed := CofinalHomotopyCompletion.holim M successorIndex

def state : completed.X 0 :=
  completion.f 0 (NegativeCyclicCompletionFixture.everywhere coefficientModule Polynomial.X)

def read (n : ℕ) (z : completed.X 0) : Fin (n + 1) → P × P :=
  (Pi.π (fun k : ℕ => A.obj (op k)) n).f 0
    (CochainComplex.sequentialHomotopyLimitFirst A 0 z)

theorem read_comparison (n : ℕ) (x : ℕ → P × P) (i : Fin (n + 1)) :
    read n (completion.f 0 x) i = x i.val := by
  have h := ConcreteCategory.congr_hom
    (CofinalHomotopyCompletion.comparison_first_projection M successorIndex 0 n) x
  exact congrArg (fun z => z i) h

theorem state_read (n : ℕ) (i : Fin (n + 1)) :
    read n state i = (Polynomial.X, 0) :=
  read_comparison n _ i

theorem state_cycle : completed.d 0 1 state = 0 := by
  have h := ConcreteCategory.congr_hom (completion.comm 0 1)
    (NegativeCyclicCompletionFixture.everywhere coefficientModule Polynomial.X)
  change completed.d 0 1 state = completion.f 1
    (M.complex.d 0 1
      (NegativeCyclicCompletionFixture.everywhere coefficientModule Polynomial.X)) at h
  rw [NegativeCyclicCompletionFixture.everywhere_cycle] at h
  exact h.trans (map_zero _)

def incoming : completed.X 0 :=
  completion.f 0
    (NegativeCyclicCompletionFixture.incomingState coefficientModule Polynomial.X)

theorem incoming_nonzero : completed.d 0 1 incoming ≠ 0 := by
  intro hzero
  have h := ConcreteCategory.congr_hom (completion.comm 0 1)
    (NegativeCyclicCompletionFixture.incomingState coefficientModule Polynomial.X)
  change completed.d 0 1 incoming = completion.f 1
    (M.complex.d 0 1
      (NegativeCyclicCompletionFixture.incomingState coefficientModule Polynomial.X)) at h
  have hsource : M.complex.d 0 1
      (NegativeCyclicCompletionFixture.incomingState coefficientModule Polynomial.X) = 0 := by
    apply CofinalHomotopyCompletion.comparison_injective M successorIndex 1
    simpa only [map_zero] using h.symm.trans hzero
  have hread := NegativeCyclicCompletionFixture.incoming_read coefficientModule Polynomial.X 0
  rw [hsource] at hread
  exact Polynomial.X_ne_zero hread.symm

def coefficientMap : completed ⟶ completed :=
  CofinalHomotopyCompletion.map M successorIndex M
    (NegativeCyclicCompletionFixture.mixedMap NegativeCyclicCompletionFixture.coefficient)
    (NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient)
    (NegativeCyclicCompletionFixture.fullMap_normalized
      NegativeCyclicCompletionFixture.coefficient)

theorem coefficient_state_read (n : ℕ) (i : Fin (n + 1)) :
    read n ((coefficientMap.f 0) state) i = (Polynomial.X ^ 2 + Polynomial.X, 0) := by
  have h := congrArg (fun f => f.f 0)
    (CofinalHomotopyCompletion.comparison_naturality M successorIndex M
      (NegativeCyclicCompletionFixture.mixedMap NegativeCyclicCompletionFixture.coefficient)
      (NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient)
      (NegativeCyclicCompletionFixture.fullMap_normalized
        NegativeCyclicCompletionFixture.coefficient))
  have hv := ConcreteCategory.congr_hom h
    (NegativeCyclicCompletionFixture.everywhere coefficientModule Polynomial.X)
  change (coefficientMap.f 0) state =
    completion.f 0 ((NegativeCyclicCompletionFixture.fullMap
      NegativeCyclicCompletionFixture.coefficient).f 0
        (NegativeCyclicCompletionFixture.everywhere coefficientModule Polynomial.X)) at hv
  rw [hv, read_comparison]
  simp [NegativeCyclicCompletionFixture.fullMap,
    MathlibExt.Algebra.Homology.GradedMixedCochainModels.termMap,
    NegativeCyclicCompletionFixture.mixedMap, NegativeCyclicCompletionFixture.factorMap,
    NegativeCyclicCompletionFixture.pairMap, NegativeCyclicCompletionFixture.everywhere,
    NegativeCyclicCompletionFixture.coefficient, NegativeCyclicCompletionFixture.substitution]

theorem coefficient_changes_state : (coefficientMap.f 0) state ≠ state := by
  intro h
  have hc := congrArg (fun z => (read 137 z ⟨137, by omega⟩).1.coeff 2) h
  rw [coefficient_state_read, state_read] at hc
  norm_num at hc

theorem coefficient_nonflat : ¬ Module.Flat ℤ P :=
  NegativeCyclicCompletionFixture.polynomial_nonflat

theorem tail_sequence_shortExact :
    (CofinalUAdicTails.quotientSequence M successorIndex).ShortExact :=
  CofinalUAdicTails.quotientSequence_shortExact M successorIndex

theorem tails_separated : IsZero (limit (CofinalUAdicTails.tower M successorIndex)) :=
  CofinalUAdicTails.limit_tower_isZero M successorIndex

abbrev forgetModules : ModuleCat ℤ ⥤ AddCommGrpCat := forget₂ _ _

local instance forgetCoChains_preservesLimits :
    PreservesLimitsOfShape ℕᵒᵖ (forgetModules.mapHomologicalComplex (.up ℤ)) :=
  HomologicalComplex.preservesLimitsOfShape_of_eval _ (fun q => by
    change PreservesLimitsOfShape ℕᵒᵖ
      (HomologicalComplex.eval (ModuleCat ℤ) (.up ℤ) q ⋙ forgetModules)
    infer_instance)

theorem forget_completion_quasiIso :
    QuasiIso (CofinalFunctorImageCompletion.comparison forgetModules M successorIndex) :=
  inferInstance

abbrev forgetCoChains := forgetModules.mapHomologicalComplex (.up ℤ)

def forgetTail (n : ℕ) :
    forgetCoChains.obj (ColumnTails.tail M (n + 1)) ⟶
      CofinalFunctorImageTails.limitTail forgetModules M successorIndex (op n) :=
  CofinalFunctorImageTails.map forgetModules M successorIndex (op n)

/-- The forgotten torsion tail still lands in the actual mapped-limit projection kernel. -/
theorem forgetTail_inclusion (n : ℕ) :
    forgetTail n ≫ kernel.ι (limit.π
      (CofinalFunctorImageCompletion.tower forgetModules M successorIndex) (op n)) =
      forgetCoChains.map (ColumnTails.inclusion M (n + 1)) ≫
        CofinalFunctorImageCompletion.strictMap forgetModules M successorIndex :=
  CofinalFunctorImageTails.map_inclusion forgetModules M successorIndex (op n)

/-- Polynomial substitution commutes with the actual coefficient-image tail map. -/
theorem forgetTail_coefficient (n : ℕ) :
    forgetTail n ≫ CofinalFunctorImageTails.modelMap forgetModules M successorIndex M
      (NegativeCyclicCompletionFixture.mixedMap NegativeCyclicCompletionFixture.coefficient)
      (NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient)
      (NegativeCyclicCompletionFixture.fullMap_normalized
        NegativeCyclicCompletionFixture.coefficient) (op n) =
      forgetCoChains.map (ColumnTails.coefficientMap M M
        (NegativeCyclicCompletionFixture.mixedMap NegativeCyclicCompletionFixture.coefficient)
        (NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient)
        (NegativeCyclicCompletionFixture.fullMap_normalized
          NegativeCyclicCompletionFixture.coefficient) (n + 1)) ≫ forgetTail n :=
  CofinalFunctorImageTails.map_model forgetModules M successorIndex M _ _ _ (op n)

end MathlibExtTest.WeightedNegativeCyclicCofinalClients
