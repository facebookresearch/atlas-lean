/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.ValuationAggregationDictatorship
public import Mathlib.Data.Fintype.Basic

/-!
# Tests for the dictatorship theorems of valuation aggregation

On the full agenda over the atoms `Bool`, with three truth values and two individuals:

* the full agenda is atomically closed and has two atoms;
* the dictatorship of individual `0` is responsive and independent of irrelevant alternatives;
* a constant aggregation function is independent of irrelevant alternatives but not weakly
  responsive, so the theorems give that it is no dictatorship and not responsive.

In two-valued logic, the hypothesis of the List–Pettit theorem that there are at least two
individuals is needed: with one individual, the identity is anonymous and systematic.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.SocialChoice.ValuationAggregationTests

open MathlibExt.GameTheory.PostLogic

/-- The agenda of all formulas over the atoms `Bool`. -/
def fullAgenda : Agenda Bool := ⟨Set.univ, ⟨.atom true, Set.mem_univ _⟩⟩

theorem fullAgenda_nontrivial : (atomicAgenda fullAgenda).Nontrivial :=
  ⟨true, Set.mem_univ _, false, Set.mem_univ _, by decide⟩

/-- The full agenda is atomically closed. -/
theorem fullAgenda_atomicallyClosed {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t)
    (A : Profile Bool n t → Valuation Bool t) :
    (valuationAggregationPredicates n t hn ht fullAgenda A).1.atomicallyClosed :=
  (valuationAggregationPredicates n t hn ht fullAgenda A).2.1.mpr
    ⟨fun _ _ _ _ => Set.mem_univ _, fun _ _ _ _ => Set.mem_univ _,
      fun _ _ _ _ _ _ => Set.mem_univ _⟩

/-- The dictatorship of individual `0` among two, with three truth values. -/
def dictator : Profile Bool 2 3 → Valuation Bool 3 := fun v => v 0

/-- The dictatorship of individual `0` is responsive and independent of irrelevant
alternatives. -/
example :
    (valuationAggregationPredicates 2 3 (by decide) (by decide) fullAgenda
        dictator).1.responsive ∧
      (valuationAggregationPredicates 2 3 (by decide) (by decide) fullAgenda
        dictator).1.independent :=
  (responsive_and_independent_iff_dictatorship _ _ fullAgenda dictator
    (fullAgenda_atomicallyClosed _ _ _) fullAgenda_nontrivial).mpr
    ((valuationAggregationPredicates 2 3 _ _ fullAgenda dictator).2.2.2.2.2.2.2.mpr
      ⟨0, fun _ _ _ => rfl⟩)

/-- The aggregation function that values every atom `0`. -/
def constantRule : Profile Bool 2 3 → Valuation Bool 3 := fun _ _ => 0

theorem constantRule_independent :
    (valuationAggregationPredicates 2 3 (by decide) (by decide) fullAgenda
      constantRule).1.independent :=
  (valuationAggregationPredicates 2 3 _ _ fullAgenda constantRule).2.2.1.mpr
    fun _ _ _ _ _ => rfl

/-- The constant rule is no dictatorship: by the theorem, since it is independent, a
dictatorship would be responsive, but its value of the atom `true` is always `0`. -/
example :
    ¬ (valuationAggregationPredicates 2 3 (by decide) (by decide) fullAgenda
      constantRule).1.dictatorship := by
  intro hd
  have h := ((responsive_and_independent_iff_dictatorship _ _ fullAgenda constantRule
    (fullAgenda_atomicallyClosed _ _ _) fullAgenda_nontrivial).mpr hd).1
  obtain ⟨p, q, k, m, -, -, -, ⟨v, hv⟩, ⟨w, hw⟩, -, -⟩ :=
    (valuationAggregationPredicates 2 3 _ _ fullAgenda constantRule).2.2.2.1.mp h
  -- Under the constant rule, the value of a literal does not depend on the profile.
  exact hw hv

/-- With one individual, the identity is anonymous and systematic in two-valued logic, on any
agenda: the List–Pettit theorem needs at least two individuals. -/
example (Y : Agenda Bool) :
    (valuationAggregationPredicates 1 2 le_rfl le_rfl Y (fun v => v 0)).1.anonymous ∧
      (valuationAggregationPredicates 1 2 le_rfl le_rfl Y (fun v => v 0)).1.systematic := by
  refine ⟨(valuationAggregationPredicates 1 2 le_rfl le_rfl Y _).2.2.2.2.1.mpr
      fun σ v φ _ => ?_,
    (valuationAggregationPredicates 1 2 le_rfl le_rfl Y _).2.2.2.2.2.1.mpr
      ⟨fun x => x 0, fun _ _ _ => rfl⟩⟩
  have h : σ 0 = 0 := Subsingleton.elim _ _
  simp only [h]

end MathlibExtTest.GameTheory.SocialChoice.ValuationAggregationTests
