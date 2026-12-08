/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matching.DeferredAcceptanceIncentives
public import Mathlib.Tactic.FinCases

/-!
# A size-two boundary for truthful stable mechanisms

Roth (1982), Theorem 3 uses three participants per side on the full domain of complete
strict reports. Here the same algorithm *is* truthful for both sides at size two.
The proof checks every deviation after representing each strict two-element order by a bit.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Matching.GaleShapley
open MathlibExt.Combinatorics.Matching.GaleShapley
open MathlibExt.GameTheory.Matching.StableMechanism

private def pairRank (swap : Bool) : Equiv.Perm (Fin 2) :=
  if swap then Equiv.swap 0 1 else Equiv.refl _

private theorem exists_bool_ranking (σ : Equiv.Perm (Fin 2)) : ∃ b, pairRank b = σ := by
  have c (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  have ne : σ 0 ≠ σ 1 := fun e => (by decide : (0 : Fin 2) ≠ 1) (σ.injective e)
  rcases c (σ 0) with h | h
  · refine ⟨false, Equiv.ext fun i => ?_⟩
    rcases c i with rfl | rfl
    · exact h.symm
    · exact ((c _).resolve_left (fun k => ne (h.trans k.symm))).symm
  · refine ⟨true, Equiv.ext fun i => ?_⟩
    rcases c i with rfl | rfl
    · simpa [pairRank] using h.symm
    · simpa [pairRank] using ((c _).resolve_right (fun k => ne (h.trans k.symm))).symm

private def rankings (a b : Bool) (i : Fin 2) : Equiv.Perm (Fin 2) :=
  pairRank (if i = 0 then a else b)

private theorem flattenReport (wp : WPrefs (Fin 2) (Fin 2)) :
    ∃ a b, (fun w => (rankingEquiv 2).symm (wp w)) = rankings a b := by
  obtain ⟨a,ha⟩ := exists_bool_ranking ((rankingEquiv 2).symm (wp 0))
  obtain ⟨b,hb⟩ := exists_bool_ranking ((rankingEquiv 2).symm (wp 1))
  refine ⟨a,b,funext fun i => ?_⟩
  fin_cases i <;> simp [rankings,ha,hb]

/-- On the full domain of strict, complete order reports with two agents on each side,
proposer DA happens to be strategy-proof for receivers as well. No agent can truncate a list. -/
theorem orderDAMechanism_two_strategyProof : IsStrategyProof (orderDAMechanism 2) := by
  refine ⟨orderDAMechanism_truthful, ?_⟩
  intro w mp wp T
  obtain ⟨a,b,hm⟩ := flattenReport mp
  obtain ⟨c,d,hw⟩ := flattenReport wp
  obtain ⟨k,hk⟩ := exists_bool_ranking ((rankingEquiv 2).symm T)
  have upd : (fun v => (rankingEquiv 2).symm (Function.update wp w T v)) =
      Function.update (rankings c d) w (pairRank k) := by
    funext v
    by_cases h : v = w
    · subst v; simp [hk]
    · simpa [Function.update_of_ne h] using congrFun hw v
  have eq : wp w = toOrder (rankings c d w) := by
    have e := congrArg (rankingEquiv 2) (congrFun hw w)
    simpa using e
  unfold orderDAMechanism
  rw [upd, hm, hw, eq]
  change ¬ (rankings c d w).symm ((gsMatching (rankings a b) (Function.update (rankings c d) w
      (pairRank k))).symm w) <
    (rankings c d w).symm ((gsMatching (rankings a b) (rankings c d)).symm w)
  exact (by decide +kernel : ∀ (a b c d k : Bool) (w : Fin 2), ¬
    (rankings c d w).symm ((gsMatching (rankings a b) (Function.update (rankings c d) w
        (pairRank k))).symm w) <
    (rankings c d w).symm ((gsMatching (rankings a b) (rankings c d)).symm w)) a b c d k w

end Cslib.Algorithms.Lean.Matching.GaleShapley
