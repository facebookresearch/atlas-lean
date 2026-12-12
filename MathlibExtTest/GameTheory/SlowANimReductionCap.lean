/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SlowANimReductionCap
import MathlibExt.GameTheory.SlowANimGeneralReduction
import Mathlib.Data.Fin.VecNotation

open MetaMathlibExt

private abbrev tall : Fin 3 → ℕ := ![3, 1, 0]

private theorem pair_cap (m : ℕ) :
    SlowANimReduced {2} (fun i => min (tall i) m) ↔ m ≤ 1 := by
  rw [slowANimReduced_iff_nirb 3 {2} (by decide) (by decide)]
  rcases m with _ | _ | _ | m
  · decide
  · decide
  · decide
  · have bound : ∀ i, tall i ≤ 3 := by decide
    have same : (fun i => min (tall i) (m + 3)) = tall :=
      funext fun i => min_eq_left (by have := bound i; omega)
    rw [same, iff_false_intro (show ¬m + 3 ≤ 1 by omega)]
    decide

private theorem tall_reduction : slowANimReduction {2} tall = ![1, 1, 0] := by
  rw [slowANimReduction_eq_min 3 {2} (by decide) tall 1 (by decide)
    ((pair_cap 1).2 le_rfl) (fun m hm _ h => hm.not_ge ((pair_cap m).1 h))]
  decide

-- A reduced cap alone does not suffice: the zero cap is reduced but gives the wrong answer.
example : SlowANimReduced {2} (fun i => min (tall i) 0) ∧
    slowANimReduction {2} tall ≠ (fun i => min (tall i) 0) := by
  exact ⟨(pair_cap 0).2 (by decide), by rw [tall_reduction]; decide⟩

-- Every stack can be emptied, but no play can empty all three: every option is a
-- nonzero terminal position. The quantifier over stacks must precede the terminal witness.
example : SlowANimReduced {2} (fun _ : Fin 3 => 1) ∧
    ¬ Relation.ReflTransGen (fun x y => y ∈ slowANimMoves {2} x)
      (fun _ : Fin 3 => 1) (fun _ => 0) := by
  let p := fun _ : Fin 3 => 1
  have ends : ∀ q ∈ slowANimMoves {2} p, slowANimMoves {2} q = ∅ ∧ q ≠ (fun _ => 0) := by
    decide
  constructor
  · have witnesses : ∀ i : Fin 3, ∃ q ∈ slowANimMoves {2} p, q i = 0 := by decide
    intro i
    obtain ⟨q, hq, hi⟩ := witnesses i
    exact ⟨q, Relation.ReflTransGen.single hq, (ends q hq).1, hi⟩
  · intro h
    rcases h.cases_head with h | ⟨q, hq, hrest⟩
    · exact (by decide : p ≠ fun _ => 0) h
    · obtain ⟨hqt, hn⟩ := ends q hq
      have he := (Relation.reflTransGen_iff_eq (r := fun x y => y ∈ slowANimMoves {2} x)
        (fun y => by rw [hqt]; exact Finset.notMem_empty y)).mp hrest
      exact hn he.symm

-- With no allowed move, the initial position itself is the only reachable terminal.
example {n : ℕ} (p : Fin n → ℕ) : slowANimReduction ∅ p = fun _ => 0 := by
  have maximal (m : ℕ) (hm : 0 < m) (hM : m ≤ Finset.univ.sup p)
      (h : SlowANimReduced ∅ (fun i => min (p i) m)) : False := by
    have allZero (i : Fin n) : p i = 0 := by
      obtain ⟨t, ht, _, hi⟩ := h i
      have he := (Relation.reflTransGen_iff_eq (r := fun x y => y ∈ slowANimMoves ∅ x)
        (fun _ => by simp [slowANimMoves])).mp ht
      rw [he] at hi
      dsimp at hi
      omega
    have hz : Finset.univ.sup p ≤ 0 := Finset.sup_le fun i _ => (allZero i).le
    omega
  simpa using slowANimReduction_eq_min n ∅ (by simp) p 0 (Nat.zero_le _)
    (by simpa using (slowANimReduced_zero (n := n) ∅)) maximal

-- A nonempty move set need not give a legal move: one occupied stack cannot pay for a pair.
example : slowANimReduction {2} (![0, 4] : Fin 2 → ℕ) = ![0, 0] := by
  let p : Fin 2 → ℕ := ![0, 4]
  have stuck (m : ℕ) : slowANimMoves {2} (fun i => min (p i) m) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    simp only [slowANimMoves, Finset.mem_image, Finset.mem_filter, Finset.mem_singleton] at hq
    obtain ⟨S, ⟨_, _, hc, hp⟩, _⟩ := hq
    have full : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by
      simpa using hc.ge)
    have h := hp 0 (full ▸ Finset.mem_univ 0)
    simp [p] at h
  rw [slowANimReduction_eq_min 2 {2} (by decide) p 0 (Nat.zero_le _)
    (by simpa using (slowANimReduced_zero (n := 2) {2})) ?_]
  · decide
  · intro k hk _ red
    obtain ⟨t, ht, _, hi⟩ := red 1
    have he := (Relation.reflTransGen_iff_eq (r := fun x y => y ∈ slowANimMoves {2} x)
      (fun y => by rw [stuck]; exact Finset.notMem_empty y)).mp ht
    rw [he] at hi
    change min 4 k = 0 at hi
    omega

-- In dimension zero, the supremum takes its empty value and there is no stack to choose.
example (p : Fin 0 → ℕ) : slowANimReduction ∅ p = fun i => min (p i) 0 :=
  slowANimReduction_eq_min 0 ∅ (by simp) p 0 (Nat.zero_le _) (fun i => i.elim0)
    (fun m hm hM => by simp at hM; omega)
