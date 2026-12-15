/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.RobinsonFouldsLCA
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the Robinson–Foulds distance via the LCA mapping

On the leaves `L = {0, 1, 2, 3}`: the tree `S` whose root has the children `{0, 1}`, `2` and `3`,
the fully binary tree `T = (((0, 1), 2), 3)`, which has the cluster `{0, 1}` of `S`, and the
fully binary tree `T' = (((0, 2), 1), 3)`, which does not. The distances are computed directly
and compared with the theorem's formula, the cluster test of the theorem decides that the
internal cluster `{0, 1}` of `S` is missing from `T'`, and the comparison theorem orders `T` and
`T'` by the clusters of `S` they miss.

Two profiles of two trees each, with their distances to supertrees and their Robinson–Foulds
supertrees:

* on the leaves `{0, 1, 2}`, the fully binary tree `T₁ = ((0, 1), 2)` and the tree `T₂` whose root
  has the three leaves as children: the supertree `A = ((0, 1), 2)` is at distance `0 + 1` from
  the profile and is a Robinson–Foulds supertree, by the comparison theorem; `B = ((0, 2), 1)`, at
  distance `2 + 1`, is not;
* the trees `T₁ = ((0, 1), 2)` on the leaves `{0, 1, 2}` and `T₂ = ((2, 3), 1)` on the leaves
  `{1, 2, 3}`, compared with supertrees on `{0, 1, 2, 3}` restricted to their leaves: the
  supertree `((0, 1), (2, 3))` is at distance `0` from the profile and is a Robinson–Foulds
  supertree, and `(((0, 2), 1), 3)`, at distance `2 + 2`, is not.
-/

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA

namespace DomainsTest.Biology.Phylogenetics.RobinsonFouldsLCA

section Trees

variable (L : Finset ℕ) (HS HT HT' : Finset (Finset ℕ)) (hL : L = {0, 1, 2, 3})
  (hS : HS = {{0, 1, 2, 3}, {0, 1}, {0}, {1}, {2}, {3}})
  (hT : HT = {{0, 1, 2, 3}, {0, 1, 2}, {0, 1}, {0}, {1}, {2}, {3}})
  (hT' : HT' = {{0, 1, 2, 3}, {0, 1, 2}, {0, 2}, {0}, {1}, {2}, {3}})

include hL hS hT hT'

-- The three trees are encoded by a hierarchy and two binary hierarchies.
example : IsHierarchy L HS ∧ IsBinaryHierarchy L HT ∧ IsBinaryHierarchy L HT' := by
  subst_vars
  unfold IsHierarchy IsBinaryHierarchy
  decide

-- `S` has one non-root internal node, the binary trees two each.
example : internalClusters L HS = {{0, 1}} ∧ internalClusters L HT = {{0, 1, 2}, {0, 1}} ∧
    internalClusters L HT' = {{0, 1, 2}, {0, 2}} := by
  subst_vars
  decide

-- The shared cluster `{0, 1}` is its own least common ancestor in `T`; in `T'` its least common
-- ancestor has the cluster `{0, 1, 2}`.
example : lcaCluster L HT {0, 1} = {0, 1} ∧ lcaCluster L HT' {0, 1} = {0, 1, 2} := by
  subst_vars
  decide

-- The distances: `RF(S, T) = 2 - 1 + 2 · 0 = 1` and `RF(S, T') = 2 - 1 + 2 · 1 = 3`.
example : rfDist L HS HT = 1 ∧ rfDist L HS HT' = 3 := by
  subst_vars
  decide

-- The theorem's formula for `RF(S, T')`, with `F_T' = {{0, 1}}`.
example : (rfDist L HS HT' : ℤ) = 2 - 1 + 2 * 1 := by
  subst_vars
  rw [(rfDist_eq_and_mem_internalClusters_iff (by unfold IsHierarchy; decide)
    (by unfold IsBinaryHierarchy; decide)).1]
  decide

-- The cluster test of the theorem: `{0, 1}` has two leaves and its least common ancestor in `T'`
-- three, so `{0, 1}` is not a cluster of a non-root internal node of `T'`.
example : ({0, 1} : Finset ℕ) ∉ internalClusters L HT' := by
  subst_vars
  rw [(rfDist_eq_and_mem_internalClusters_iff (HS := {{0, 1, 2, 3}, {0, 1}, {0}, {1}, {2}, {3}})
    (by unfold IsHierarchy; decide) (by unfold IsBinaryHierarchy; decide)).2 {0, 1}
    (by decide)]
  decide

-- The comparison theorem: `T` misses no cluster of `S` and `T'` misses `{0, 1}`, so
-- `RF(S, T) ≤ RF(S, T')`, and `RF(S, T') ≤ RF(S, T)` fails.
example : rfDist L HS HT ≤ rfDist L HS HT' ∧ ¬rfDist L HS HT' ≤ rfDist L HS HT := by
  have h : IsHierarchy L HS ∧ IsBinaryHierarchy L HT ∧ IsBinaryHierarchy L HT' := by
    subst_vars
    unfold IsHierarchy IsBinaryHierarchy
    decide
  have hc := (card_internalClusters h.2.1).trans (card_internalClusters h.2.2).symm
  rw [rfDist_le_rfDist_iff h.1 h.2.1 h.2.2 hc, rfDist_le_rfDist_iff h.1 h.2.2 h.2.1 hc.symm]
  subst_vars
  decide

end Trees

section ThreeLeaves

variable (L : Finset ℕ) (H₁ H₂ HA HB : Finset (Finset ℕ)) (hL : L = {0, 1, 2})
  (h₁ : H₁ = {{0, 1, 2}, {0, 1}, {0}, {1}, {2}}) (h₂ : H₂ = {{0, 1, 2}, {0}, {1}, {2}})
  (hA : HA = {{0, 1, 2}, {0, 1}, {0}, {1}, {2}}) (hB : HB = {{0, 1, 2}, {0, 2}, {0}, {1}, {2}})

include hL h₁ h₂ hA hB

-- The distances from the profile `(T₁, T₂)`: `RF(𝒫, A) = 0 + 1` and `RF(𝒫, B) = 2 + 1`.
example : profileRFDist ![L, L] ![H₁, H₂] HA = 1 ∧ profileRFDist ![L, L] ![H₁, H₂] HB = 3 := by
  subst_vars
  decide

-- `A` is a Robinson–Foulds supertree of the profile. By the comparison theorem, no fully binary
-- tree on `{0, 1, 2}` is closer than `A` to `T₁`, as `A` misses no cluster of `T₁`, or to `T₂`,
-- which has no non-root internal node.
example : IsRFSupertree ![L, L] ![H₁, H₂] HA := by
  have hU : Finset.univ.biUnion ![L, L] = L := by
    subst_vars
    decide
  have h : IsHierarchy L H₁ ∧ IsHierarchy L H₂ ∧ IsBinaryHierarchy L HA := by
    subst_vars
    unfold IsHierarchy IsBinaryHierarchy
    decide
  have hF₁ : ((internalClusters L H₁).filter (· ∉ internalClusters L HA)).card = 0 := by
    subst_vars
    decide
  have hF₂ : internalClusters L H₂ = ∅ := by
    subst_vars
    decide
  rw [IsRFSupertree, hU]
  refine ⟨h.2.2, fun HT' hT' => ?_⟩
  have hc := (card_internalClusters h.2.2).trans (card_internalClusters hT').symm
  have e₁ := (rfDist_le_rfDist_iff h.1 h.2.2 hT' hc).2 (by rw [hF₁]; exact Nat.zero_le _)
  have e₂ := (rfDist_le_rfDist_iff h.2.1 h.2.2 hT' hc).2 (by simp [hF₂])
  simp only [profileRFDist, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  omega

-- `B` is not a Robinson–Foulds supertree: `A` is closer to the profile.
example : ¬IsRFSupertree ![L, L] ![H₁, H₂] HB := by
  subst_vars
  rintro ⟨-, h⟩
  have hle := h {{0, 1, 2}, {0, 1}, {0}, {1}, {2}} (by unfold IsBinaryHierarchy; decide)
  revert hle
  decide

-- The tree `T₂` of the profile, whose root has the three leaves as children, is at distance
-- `1 + 0` from the profile, as close as `A`, but it is not fully binary, so it is not a
-- Robinson–Foulds supertree.
example : profileRFDist ![L, L] ![H₁, H₂] H₂ = 1 ∧ ¬IsRFSupertree ![L, L] ![H₁, H₂] H₂ := by
  refine ⟨by subst_vars; decide, ?_⟩
  have hU : Finset.univ.biUnion ![L, L] = L := by
    subst_vars
    decide
  rw [IsRFSupertree, hU]
  rintro ⟨hb, -⟩
  subst_vars
  revert hb
  unfold IsBinaryHierarchy
  decide

-- With `T₂` alone as the profile, `T₂` itself is at distance `0`, yet `A`, at distance `1`, is
-- a Robinson–Foulds supertree: the competitors are the fully binary trees on `{0, 1, 2}`, and
-- each of them is at distance `1` from `T₂`.
example : profileRFDist ![L] ![H₂] H₂ = 0 ∧ profileRFDist ![L] ![H₂] HA = 1 ∧
    IsRFSupertree ![L] ![H₂] HA := by
  refine ⟨by subst_vars; decide, by subst_vars; decide, ?_⟩
  have hU : Finset.univ.biUnion ![L] = L := by
    subst_vars
    decide
  have h : IsHierarchy L H₂ ∧ IsBinaryHierarchy L HA := by
    subst_vars
    unfold IsHierarchy IsBinaryHierarchy
    decide
  have hF₂ : internalClusters L H₂ = ∅ := by
    subst_vars
    decide
  rw [IsRFSupertree, hU]
  refine ⟨h.2, fun HT' hT' => ?_⟩
  have hc := (card_internalClusters h.2).trans (card_internalClusters hT').symm
  have e := (rfDist_le_rfDist_iff h.1 h.2 hT' hc).2 (by simp [hF₂])
  simpa only [profileRFDist, Fin.sum_univ_one, Matrix.cons_val_zero] using e

end ThreeLeaves

section OverlappingLeaves

variable (L₁ L₂ : Finset ℕ) (H₁ H₂ HT HT' : Finset (Finset ℕ)) (hL₁ : L₁ = {0, 1, 2})
  (hL₂ : L₂ = {1, 2, 3}) (h₁ : H₁ = {{0, 1, 2}, {0, 1}, {0}, {1}, {2}})
  (h₂ : H₂ = {{1, 2, 3}, {2, 3}, {1}, {2}, {3}})
  (hT : HT = {{0, 1, 2, 3}, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}})
  (hT' : HT' = {{0, 1, 2, 3}, {0, 1, 2}, {0, 2}, {0}, {1}, {2}, {3}})

include hL₁ hL₂ h₁ h₂ hT hT'

-- Restricted to the leaves `{1, 2, 3}` of `T₂`, the supertree `(((0, 2), 1), 3)` has the internal
-- cluster `{1, 2}`, and `T₂` has `{2, 3}`.
example : internalClusters L₂ (HT'.image (· ∩ L₂)) = {{1, 2}} ∧
    internalClusters L₂ H₂ = {{2, 3}} := by
  subst_vars
  decide

-- The distances from the profile: `0 + 0` for `((0, 1), (2, 3))`, and `2 + 2` for
-- `(((0, 2), 1), 3)`.
example : profileRFDist ![L₁, L₂] ![H₁, H₂] HT = 0 ∧ profileRFDist ![L₁, L₂] ![H₁, H₂] HT' = 4 := by
  subst_vars
  decide

-- `((0, 1), (2, 3))`, a fully binary tree on all the leaves `{0, 1, 2, 3}` at distance `0` from the
-- profile, is a Robinson–Foulds supertree.
example : IsRFSupertree ![L₁, L₂] ![H₁, H₂] HT := by
  have h0 : profileRFDist ![L₁, L₂] ![H₁, H₂] HT = 0 := by
    subst_vars
    decide
  refine ⟨?_, fun _ _ => by rw [h0]; exact Nat.zero_le _⟩
  subst_vars
  unfold IsBinaryHierarchy
  decide

-- `(((0, 2), 1), 3)` is not a Robinson–Foulds supertree: `((0, 1), (2, 3))` is closer to the
-- profile.
example : ¬IsRFSupertree ![L₁, L₂] ![H₁, H₂] HT' := by
  subst_vars
  rintro ⟨-, h⟩
  have hle := h {{0, 1, 2, 3}, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}}
    (by unfold IsBinaryHierarchy; decide)
  revert hle
  decide

end OverlappingLeaves

end DomainsTest.Biology.Phylogenetics.RobinsonFouldsLCA
