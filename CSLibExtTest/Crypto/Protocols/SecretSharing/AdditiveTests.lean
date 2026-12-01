/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.SecretSharing.Additive
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic

open scoped BigOperators ENNReal

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply uniformOfFintype_map_equiv)

private def shareThree (r : Fin 2 → ZMod 3) (z : ZMod 3) : Fin 3 → ZMod 3 :=
  Fin.snoc r (z - ∑ k, r k)

private def pairView (i j : Fin 3) (z : ZMod 3) (r : Fin 2 → ZMod 3) : ZMod 3 × ZMod 3 :=
  (shareThree r z i, shareThree r z j)

-- The nine seed pairs reconstruct all three secrets, computed by finite enumeration.
example : ∀ (z x y : ZMod 3), ∑ i, shareThree ![x, y] z i = z := by decide

-- At the minimum party count, seed share 2 and secret 1 give residual share 2.
example : (Fin.snoc ![2] (1 - ∑ k : Fin 1, ![2] k) : Fin 2 → ZMod 3) = ![2, 2] := by decide

private theorem pair_mass (f : (Fin 2 → ZMod 3) → ZMod 3 × ZMod 3) (a : ZMod 3 × ZMod 3)
    (h : (Finset.univ.filter fun r : ZMod 3 × ZMod 3 => a = f ![r.1, r.2]).card = 1) :
    ((uniformOfFintype (Fin 2 → ZMod 3)).map f) a = (9 : ℝ≥0∞)⁻¹ := by
  let e := finTwoArrowEquiv (ZMod 3)
  have he : f = (fun r : ZMod 3 × ZMod 3 => f ![r.1, r.2]) ∘ e := by
    funext r
    exact (congrArg f (e.symm_apply_apply r)).symm
  rw [he, ← PMF.map_comp, uniformOfFintype_map_equiv, PMF.map_apply, tsum_fintype]
  simp only [uniformOfFintype_apply, Fintype.card_prod, ZMod.card]
  rw [← Finset.sum_filter, Finset.sum_const, h, one_nsmul]
  norm_num

-- Enumerate the preimages of every pair of observations, for every secret, testing all
-- two-party coalitions: the two seed shares, and each seed share paired with the residual.
private theorem pair_counts : ∀ (z a b : ZMod 3),
    (Finset.univ.filter fun r : ZMod 3 × ZMod 3 => (a, b) = pairView 0 1 z ![r.1, r.2]).card = 1 ∧
    (Finset.univ.filter fun r : ZMod 3 × ZMod 3 => (a, b) = pairView 0 2 z ![r.1, r.2]).card = 1 ∧
    (Finset.univ.filter fun r : ZMod 3 × ZMod 3 => (a, b) = pairView 1 2 z ![r.1, r.2]).card = 1 := by
  decide

example (z a b : ZMod 3) :
    ((uniformOfFintype (Fin 2 → ZMod 3)).map (pairView 0 1 z)) (a, b) = (9 : ℝ≥0∞)⁻¹ ∧
    ((uniformOfFintype (Fin 2 → ZMod 3)).map (pairView 0 2 z)) (a, b) = (9 : ℝ≥0∞)⁻¹ ∧
    ((uniformOfFintype (Fin 2 → ZMod 3)).map (pairView 1 2 z)) (a, b) = (9 : ℝ≥0∞)⁻¹ :=
  ⟨pair_mass _ _ (pair_counts z a b).1, pair_mass _ _ (pair_counts z a b).2.1,
    pair_mass _ _ (pair_counts z a b).2.2⟩

-- The empty view is deterministic, not just independent of the secret.
example (z : ZMod 3) (v : (∅ : Finset (Fin 3)) → ZMod 3) :
    viewDistOf (uniformOfFintype (Fin 2 → ZMod 3)) shareThree ∅ z v = 1 := by
  have h : (fun r (i : (∅ : Finset (Fin 3))) => shareThree r z i) = Function.const _ v := by
    funext r i
    exact (Finset.notMem_empty i.1 i.2).elim
  rw [viewDistOf, h, PMF.map_const, PMF.pure_apply_self]

-- A client uses the public theorem to compare two secrets for a coalition containing
-- the residual share. The preceding computations do not use the theorem.
example :
    viewDistOf (uniformOfFintype (Fin 2 → ZMod 3)) shareThree {0, 2} 1 =
      viewDistOf (uniformOfFintype (Fin 2 → ZMod 3)) shareThree {0, 2} 2 := by
  have hs : ({0, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
  exact ((additive_sharing_spec (m := 2) (by decide) (1 : ZMod 3)).2 _ hs).trans
    ((additive_sharing_spec (m := 2) (by decide) (2 : ZMod 3)).2 _ hs).symm

end Cslib.Crypto.Protocols.SecretSharing
