/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.StableMatchingDistribLattice
public import CSLibExt.Algorithms.Lean.Matching.GaleShapleyRankings

/-! # Deferred acceptance computes the ends of the lattice of stable matchings

For `n` proposers and `n` receivers with rankings, the stable matchings form a bounded
distributive lattice under the proposers' order
(`MathlibExt.GameTheory.Matching.StableMatchingDistribLattice`). The proposer-proposing
Gale–Shapley matching is its top and the receiver-proposing one, read from the proposers' side,
its bottom (Gale and Shapley, *Amer. Math. Monthly* 69 (1962), Theorem 2; Gusfield and Irving,
*The Stable Marriage Problem*, 1989, §1.3.1).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Matching.GaleShapley

open MathlibExt.Combinatorics.Matching.GaleShapley (IsStable isStable_symm_iff)
open MathlibExt.GameTheory.Matching.StableMatchingDistribLattice

variable {n : ℕ}

/-- Ranking preferences of proposers are decidable. -/
instance decidableRel_mprefs (mp : Fin n → Equiv.Perm (Fin n)) (m : Fin n) :
    DecidableRel (mprefs mp m).lt :=
  fun a b => inferInstanceAs (Decidable ((mp m).symm a < (mp m).symm b))

/-- Ranking preferences of receivers are decidable. -/
instance decidableRel_wprefs (wp : Fin n → Equiv.Perm (Fin n)) (w : Fin n) :
    DecidableRel (wprefs wp w).lt :=
  fun a b => inferInstanceAs (Decidable ((wp w).symm a < (wp w).symm b))

/-- **Proposer-proposing deferred acceptance is the top stable matching.** -/
theorem top_eq_gsMatching (mp wp : Fin n → Equiv.Perm (Fin n)) :
    (⊤ : StableMatching (mprefs mp) (wprefs wp)) =
      ⟨gsMatching mp wp, isStable_gsMatching mp wp⟩ :=
  (top_le_iff.1 (le_iff_menWeaklyPrefer.2 fun m =>
    gsMatching_proposer_optimal mp wp (⊤ : StableMatching (mprefs mp) (wprefs wp)).isStable
      m)).symm

/-- **Receiver-proposing deferred acceptance is the bottom stable matching.** -/
theorem bot_eq_gsMatching_symm (mp wp : Fin n → Equiv.Perm (Fin n)) :
    (⊥ : StableMatching (mprefs mp) (wprefs wp)) =
      ⟨(gsMatching wp mp).symm, isStable_gsMatching_symm mp wp⟩ :=
  (le_bot_iff.1 (le_iff_menWeaklyPrefer.2 fun m =>
    gsMatching_receiver_pessimal wp mp
      ((isStable_symm_iff (mprefs mp) (wprefs wp) _).2
        (⊥ : StableMatching (mprefs mp) (wprefs wp)).isStable) m)).symm

/-- **Every stable matching lies between the two deferred-acceptance outcomes.** -/
theorem gsMatching_symm_le_le_gsMatching (mp wp : Fin n → Equiv.Perm (Fin n))
    (μ : StableMatching (mprefs mp) (wprefs wp)) :
    (⟨(gsMatching wp mp).symm, isStable_gsMatching_symm mp wp⟩ :
        StableMatching (mprefs mp) (wprefs wp)) ≤ μ ∧
      μ ≤ ⟨gsMatching mp wp, isStable_gsMatching mp wp⟩ := by
  rw [← top_eq_gsMatching, ← bot_eq_gsMatching_symm]
  exact ⟨bot_le, le_top⟩

end Cslib.Algorithms.Lean.Matching.GaleShapley
