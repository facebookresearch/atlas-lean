/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matching.GaleShapleyRankings

/-!
# Tests for rankings, preference orders and the Gale–Shapley matching

Boundary sizes `n = 0` and `n = 1`, and Roth's 1982 market with three men and three women,
presented by rankings: deferred acceptance returns Roth's men-preferred stable matching `x`, the
women-proposing run returns his women-preferred stable matching `y`, and these are its only two
stable matchings.
-/

namespace Cslib.Algorithms.Lean.Matching.GaleShapley

open MathlibExt.Combinatorics.Matching.GaleShapley (IsStable)
open MathlibExt.GameTheory.Matching.StableMechanism

/-! ## Boundary sizes -/

/-- With no agents, deferred acceptance makes no proposal. -/
example (mp wp : Fin 0 → Equiv.Perm (Fin 0)) : galeShapley mp wp = init 0 := rfl

/-- With no agents, the empty matching is the man-optimal stable matching. -/
example (mp wp : Fin 0 → Equiv.Perm (Fin 0)) (μ : Fin 0 ≃ Fin 0) :
    IsManOptimalStable (mprefs mp) (wprefs wp) μ :=
  (isManOptimalStable_iff_eq_gsMatching mp wp μ).2 (Equiv.ext fun m => m.elim0)

/-- The only ranking of one agent. -/
example (σ : Equiv.Perm (Fin 1)) : σ = Equiv.refl (Fin 1) :=
  Equiv.ext fun _ => Subsingleton.elim _ _

/-- With one agent on each side, the proposer makes exactly one proposal. -/
example :
    (galeShapley (n := 1) (fun _ => Equiv.refl _) fun _ => Equiv.refl _).next[(0 : Fin 1)] =
      1 := by
  decide

/-- With one agent on each side, the only perfect matching is the man-optimal stable matching. -/
example (mp wp : Fin 1 → Equiv.Perm (Fin 1)) :
    IsManOptimalStable (mprefs mp) (wprefs wp) (Equiv.refl (Fin 1)) :=
  (isManOptimalStable_iff_eq_gsMatching mp wp _).2 (Equiv.ext fun _ => Subsingleton.elim _ _)

/-! ## Roth's market -/

/-- Rankings of Roth's men: `m₁ : w₂ ≻ w₁ ≻ w₃`, `m₂ : w₁ ≻ w₂ ≻ w₃`, `m₃ : w₁ ≻ w₂ ≻ w₃`. -/
private def rothMenRankings : Fin 3 → Equiv.Perm (Fin 3) :=
  ![⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩, Equiv.refl _, Equiv.refl _]

/-- Rankings of Roth's women: `w₁ : m₁ ≻ m₃ ≻ m₂`, `w₂ : m₃ ≻ m₁ ≻ m₂`, `w₃ : m₁ ≻ m₂ ≻ m₃`. -/
private def rothWomenRankings : Fin 3 → Equiv.Perm (Fin 3) :=
  ![⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩,
    ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, Equiv.refl _]

private theorem mprefs_rothMenRankings : mprefs rothMenRankings = rothMenPrefs := by
  funext m
  refine MathlibExt.Order.StrictTotalOrder.ext (funext fun a => funext fun b => propext ?_)
  change (rothMenRankings m).symm a < (rothMenRankings m).symm b ↔
    rothMenRank m a < rothMenRank m b
  revert m a b
  decide

private theorem wprefs_rothWomenRankings : wprefs rothWomenRankings = rothWomenPrefs := by
  funext w
  refine MathlibExt.Order.StrictTotalOrder.ext (funext fun a => funext fun b => propext ?_)
  change (rothWomenRankings w).symm a < (rothWomenRankings w).symm b ↔
    rothWomenRank w a < rothWomenRank w b
  revert w a b
  decide

/-- Men-proposing deferred acceptance returns Roth's matching `x`. -/
example : gsMatching rothMenRankings rothWomenRankings = rothX :=
  Equiv.ext (by decide)

/-- Women-proposing deferred acceptance returns Roth's matching `y`. -/
example : (gsMatching rothWomenRankings rothMenRankings).symm = rothY :=
  Equiv.ext (by decide)

/-- `x` is the man-optimal stable matching of Roth's market, through the rankings. -/
example : IsManOptimalStable rothMenPrefs rothWomenPrefs rothX := by
  have h := isManOptimalStable_gsMatching rothMenRankings rothWomenRankings
  rw [mprefs_rothMenRankings, wprefs_rothWomenRankings,
    show gsMatching rothMenRankings rothWomenRankings = rothX from Equiv.ext (by decide)] at h
  exact h

/-- Roth's market has two stable matchings, the two outcomes of deferred acceptance. -/
example (μ : Fin 3 ≃ Fin 3) :
    IsStable rothMenPrefs rothWomenPrefs μ ↔
      μ = gsMatching rothMenRankings rothWomenRankings ∨
        μ = (gsMatching rothWomenRankings rothMenRankings).symm := by
  rw [roth_isStable_iff, show gsMatching rothMenRankings rothWomenRankings = rothX from
    Equiv.ext (by decide), show (gsMatching rothWomenRankings rothMenRankings).symm = rothY from
    Equiv.ext (by decide)]

/-- The rank-function and ranking encodings agree on Roth's men. -/
example (m : Fin 3) :
    rankOrder (fun a => ((rothMenRankings m).symm a : ℕ))
        (Fin.val_injective.comp (rothMenRankings m).symm.injective) = rothMenPrefs m := by
  rw [rankOrder_eq_toOrder, ← mprefs_rothMenRankings]
  rfl

/-- A preference profile of the enumerative development is solved by the Gale–Shapley matching. -/
example :
    MetaMathlibExt.StableMatchingSequences.IsStableMatching (rothMenRankings, rothWomenRankings)
      rothX := by
  have h := isStableMatching_gsMatching (rothMenRankings, rothWomenRankings)
  rwa [show gsMatching rothMenRankings rothWomenRankings = rothX from Equiv.ext (by decide)] at h

/-- Rankings and orders correspond: Roth's men's orders come from exactly one family of
rankings. -/
example (σ : Fin 3 → Equiv.Perm (Fin 3)) (h : mprefs σ = rothMenPrefs) : σ = rothMenRankings :=
  funext fun m => toOrder_injective
    ((congrFun h m).trans (congrFun mprefs_rothMenRankings m).symm)

/-- The equivalence recovers Roth's men's rankings from their orders. -/
example : (rankingEquiv 3).symm (rothMenPrefs 0) = rothMenRankings 0 := by
  have h : rothMenPrefs 0 = (rankingEquiv 3) (rothMenRankings 0) := by
    rw [rankingEquiv_apply]
    exact (congrFun mprefs_rothMenRankings 0).symm
  rw [h]
  exact Equiv.symm_apply_apply _ _

end Cslib.Algorithms.Lean.Matching.GaleShapley
