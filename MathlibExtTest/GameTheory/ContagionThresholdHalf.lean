/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ContagionThresholdHalf
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for Morris's 1/2 bound on the contagion threshold

* On the graph on `ℕ` that pairs `2k` with `2k + 1`, no vertex is isolated, so the bound
  applies: its contagion threshold is at most `1/2`, and for `q = 3/4` the set `{0, 1}` is not
  contagious under either dynamics.
* On the graph on `ℕ` with no edges, every vertex adopts at once, so the empty set is contagious
  for every `q`: the hypothesis that no vertex is isolated cannot be dropped.
-/

open MathlibExt.GameTheory.NetworkCoordination

namespace MathlibExtTest.GameTheory.ContagionThresholdHalf

-- The graph on `ℕ` that pairs `2k` with `2k + 1`.
def pairing : SimpleGraph ℕ where
  Adj a b := a ≠ b ∧ a / 2 = b / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

-- Each vertex of `pairing` has at most two neighbors.
noncomputable instance (n : ℕ) : Fintype (pairing.neighborSet n) :=
  (((Set.finite_singleton (2 * (n / 2))).insert (2 * (n / 2) + 1)).subset fun m hm => by
    have h : n ≠ m ∧ n / 2 = m / 2 := hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega).fintype

-- No vertex of `pairing` is isolated.
theorem pairing_not_isIsolated (n : ℕ) : ¬pairing.IsIsolated n := fun h =>
  h (if n % 2 = 0 then n + 1 else n - 1) (by
    change n ≠ _ ∧ n / 2 = _ / 2
    split_ifs <;> omega)

example : contagionThreshold pairing ≤ 1 / 2 :=
  (contagionThreshold_le_half pairing pairing_not_isIsolated).2

example : ¬IsContagious pairing (3 / 4) (({0, 1} : Finset ℕ) : Set ℕ) ∧
    ¬IsBestResponseContagious pairing (3 / 4) (({0, 1} : Finset ℕ) : Set ℕ) :=
  (contagionThreshold_le_half pairing pairing_not_isIsolated).1 (3 / 4) (by norm_num) {0, 1}

example (q : ℝ) (S : Set ℕ) (v : ℕ) (hv : v ∈ S) (h : v ∉ bestResponseStep pairing q S) :
    v ∈ adoptersAfter pairing q S 1 ∧ v ∉ bestResponseAfter pairing q S 1 :=
  ⟨Or.inl hv, h⟩

example (q : ℝ) (S : Set ℕ) :
    IsBestResponseContagious pairing q S ↔
      ∀ v, ∃ n : ℕ, ∀ k ≥ n, v ∈ bestResponseAfter pairing q S k := Iff.rfl

-- The graph on `ℕ` with no edges is locally finite.
noncomputable instance (n : ℕ) : Fintype ((⊥ : SimpleGraph ℕ).neighborSet n) :=
  (Set.finite_empty.subset fun m hm => by simp at hm).fintype

-- On the graph with no edges, the empty set is contagious for every `q`.
example (q : ℝ) : IsContagious (⊥ : SimpleGraph ℕ) q ∅ := by
  intro v
  refine ⟨1, fun k hk => adoptersAfter_mono _ q ∅ hk ?_⟩
  refine Or.inr ?_
  change q * ((⊥ : SimpleGraph ℕ).degree v : ℝ) ≤ neighborAdopters ⊥ ∅ v
  have hdeg : (⊥ : SimpleGraph ℕ).degree v = 0 := by
    rw [SimpleGraph.degree, Finset.card_eq_zero]
    ext w
    simp
  rw [hdeg]
  simp

end MathlibExtTest.GameTheory.ContagionThresholdHalf
