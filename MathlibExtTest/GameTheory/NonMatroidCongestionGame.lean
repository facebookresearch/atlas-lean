/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.NonMatroidCongestionGame

/-! Tests for exponentially long best-response sequences beyond matroids.

* The family `{{0, 1}, {2, 3}}` on `Fin 4`, whose two sets have the same size, is a nonempty
  anti-chain that is the set of bases of no matroid: no element of `{2, 3}` can replace `0` in
  `{0, 1}` within the family, as the exchange property of matroid bases asks.
* `WantedExt.GameTheory.MatroidCongestionGameWanted.exists_exponential_bestResponse_sequence`
  then gives, for `n = 2`, a congestion game with eight players whose strategies use the images
  of `{0, 1}` and `{2, 3}` under injections of `Fin 4` into its resources, and a sequence of four
  best-response moves. -/

@[expose] public section

open Finset MathlibExt.GameTheory.PotentialGame

namespace MathlibExtTest.GameTheory.NonMatroidCongestionGame

/- The family `{{0, 1}, {2, 3}}` on `Fin 4`. -/
private def pairs : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}

private theorem pairs_nonempty : pairs.Nonempty := ⟨{0, 1}, by simp [pairs]⟩

private theorem pairs_isAntichain : IsAntichain (· ⊆ ·) (pairs : Set (Finset (Fin 4))) := by
  intro X hX Y hY hXY
  simp only [pairs, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp_all [subset_iff]

/- The family `{{0, 1}, {2, 3}}` on `Fin 4` is the set of bases of no matroid: in a matroid with
bases `{0, 1}` and `{2, 3}`, some `f ∈ {2, 3}` would make `{f, 1}` a base. -/
private theorem pairs_not_isBase :
    ¬ ∃ M : Matroid (Fin 4), ∀ B : Finset (Fin 4), M.IsBase (B : Set (Fin 4)) ↔ B ∈ pairs := by
  rintro ⟨M, hM⟩
  have h01 := (hM {0, 1}).2 (by simp [pairs])
  have h23 := (hM {2, 3}).2 (by simp [pairs])
  obtain ⟨f, hf, hbase⟩ := h01.exchange h23 (e := 0) (by simp)
  have hf' : f = 2 ∨ f = 3 := by
    simp only [coe_insert, coe_singleton, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hf
    omega
  have hset : insert f ((({0, 1} : Finset (Fin 4)) : Set (Fin 4)) \ {0}) =
      (({f, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext x
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    omega
  rw [hset, hM] at hbase
  rcases hf' with rfl | rfl <;> revert hbase <;> decide

/-- With `n = 2`, the family `{{0, 1}, {2, 3}}` gives a congestion game with eight players, each
with the strategy space `{{0, 1}, {2, 3}}` carried into the resources by an injection, and a
sequence of four best-response moves. -/
example : ∃ (R' : Type) (_ : Fintype R') (_ : DecidableEq R') (S : Fin (4 * 2) → Type)
    (G : CongestionGame (Fin (4 * 2)) R' S) (f : Fin (4 * 2) → Fin 4 ↪ R'),
    (∀ i (B : Finset R'), (∃ a, G.uses i a = B) ↔ ∃ X ∈ pairs, B = X.map (f i)) ∧
      ∃ s : ℕ → ∀ i, S i, ∀ j < 4, BestResponseMove G.cost (s (j + 1)) (s j) := by
  obtain ⟨C, hC⟩ :=
    WantedExt.GameTheory.MatroidCongestionGameWanted.exists_exponential_bestResponse_sequence
  obtain ⟨R', _, _, S, G, f, -, -, huses, -, -, s, hs⟩ :=
    hC (Fin 4) pairs pairs_nonempty pairs_isAntichain pairs_not_isBase 2 (by norm_num)
  exact ⟨R', inferInstance, inferInstance, S, G, f, huses, s, fun j hj => hs j (by norm_num [hj])⟩

end MathlibExtTest.GameTheory.NonMatroidCongestionGame
