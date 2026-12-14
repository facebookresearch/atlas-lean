/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.OperationsResearch.FacilityLocation.CooperativeGame
import MathlibExt.GameTheory.ApproximateCore

namespace Domains.OperationsResearch.FacilityLocation

open MathlibExt.GameTheory.ApproximateCore

variable {Facility Agent : Type*}

-- The empty coalition costs nothing, whatever the instance.
example [Fintype Facility] [Nonempty Facility] (P : Instance Facility Agent) :
    P.coalitionCost ∅ = 0 := by
  simp [Instance.coalitionCost]

-- Every coalition cost is nonnegative, since opening and connection costs are.
private theorem coalitionCost_nonneg [Fintype Facility] [Nonempty Facility]
    (P : Instance Facility Agent) (S : Finset Agent) : 0 ≤ P.coalitionCost S := by
  unfold Instance.coalitionCost
  split_ifs
  · exact Finset.le_inf' _ _ fun F _ =>
      add_nonneg (Finset.sum_nonneg fun i _ => P.openingCost_nonneg i)
        (Finset.sum_nonneg fun j _ => Finset.le_inf' _ _ fun i _ => P.connectionCost_nonneg i j)
  · exact le_rfl

-- Opening any nonempty set of facilities and connecting each agent to a nearest one bounds the
-- cost of a nonempty coalition from above.
example [Fintype Facility] [Nonempty Facility] (P : Instance Facility Agent) (S : Finset Agent)
    (hS : S.Nonempty) (F : Finset Facility) (hF : F.Nonempty) :
    P.coalitionCost S ≤
      (∑ i ∈ F, P.openingCost i) + ∑ j ∈ S, F.inf' hF fun i => P.connectionCost i j := by
  rw [Instance.coalitionCost, if_pos hS]
  exact Finset.inf'_le _ (Finset.mem_univ (⟨F, hF⟩ : {F : Finset Facility // F.Nonempty}))

/-- The only nonempty set of facilities of type `Unit` is `{()}`. -/
private theorem unit_finset_eq {s : Finset Unit} (hs : s.Nonempty) : s = {()} := by
  obtain ⟨y, hy⟩ := hs
  ext x
  cases x
  cases y
  simp [hy]

private theorem value_unit (P : Instance Unit Agent) (S : Finset Agent) (F : Finset Unit)
    (hF : F.Nonempty) :
    (∑ i ∈ F, P.openingCost i) + ∑ j ∈ S, F.inf' hF (fun i => P.connectionCost i j) =
      P.openingCost () + ∑ j ∈ S, P.connectionCost () j := by
  obtain rfl := unit_finset_eq hF
  simp

-- With a single facility, a nonempty coalition pays its opening cost plus every connection.
private theorem coalitionCost_unit (P : Instance Unit Agent) (S : Finset Agent)
    (hS : S.Nonempty) :
    P.coalitionCost S = P.openingCost () + ∑ j ∈ S, P.connectionCost () j := by
  rw [Instance.coalitionCost, if_pos hS]
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ
      (⟨Finset.univ, Finset.univ_nonempty⟩ : {F : Finset Unit // F.Nonempty}))).trans_eq
      (value_unit P S _ _)
  · exact Finset.le_inf' _ _ fun F _ => (value_unit P S F.1 F.2).ge

/-- One facility and one agent at connection cost zero: the facility and the agent are distinct
points at distance zero. -/
private noncomputable def zeroInstance : Instance Unit Unit where
  openingCost := fun _ => 1
  connectionCost := fun _ _ => 0
  openingCost_nonneg := fun _ => zero_le_one
  connectionCost_nonneg := fun _ _ => le_rfl

-- The zero connection cost is metric in the pseudometric sense of `IsMetric`.
example : zeroInstance.IsMetric :=
  ⟨fun _ _ => 0, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => by simp, fun _ _ => rfl⟩

example : (Sum.inl () : Unit ⊕ Unit) ≠ Sum.inr () := Sum.inl_ne_inr

-- The single agent pays the opening cost and nothing to connect.
example : zeroInstance.coalitionCost {()} = 1 := by
  rw [coalitionCost_unit zeroInstance {()} (Finset.singleton_nonempty ())]
  simp [zeroInstance]

-- The zero allocation is in the `0`-core of every facility location cost-sharing game.
example [Fintype Facility] [Nonempty Facility] [Fintype Agent] (P : Instance Facility Agent) :
    IsGammaCore P.costGame 0 (fun _ => 0) where
  budgetBalance := by simp
  noOvercharge S := by
    rw [Finset.sum_const_zero]
    exact coalitionCost_nonneg P _

end Domains.OperationsResearch.FacilityLocation
