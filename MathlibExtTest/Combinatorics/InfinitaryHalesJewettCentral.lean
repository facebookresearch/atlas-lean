/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.InfinitaryHalesJewettCentral

open MetaMathlibExt

-- On a singleton alphabet, two increasing stages can both be evaluated at the unique letter.
example {D : Set (FreeSemigroup Unit)} (hD : IsCentralSet D) :
    ∃ w : ℕ → FreeSemigroup (Unit ⊕ Fin 1),
      (∀ k, Sum.inr 0 ∈ (w k).head :: (w k).tail) ∧
      FreeSemigroup.map (Sum.elim id (fun _ => ())) (w 0) *
        FreeSemigroup.map (Sum.elim id (fun _ => ())) (w 1) ∈ D := by
  let A : ℕ → Finset Unit := fun _ => {()}
  obtain ⟨w, hvar, hprod⟩ := exists_variableWords_prod_mem_of_isCentralSet A
    (fun _ _ _ => le_rfl) (fun x => ⟨0, by cases x; simp [A]⟩) 1 hD
  refine ⟨w, fun k => hvar k 0, ?_⟩
  have hm : StrictMono (fun i : Fin 2 => (i : ℕ)) := fun _ _ h => h
  simpa using hprod 1 (fun i => (i : ℕ)) (fun _ _ => ()) hm (fun _ _ => by simp [A])

-- The theorem also applies to words with no variables.
example {D : Set (FreeSemigroup Unit)} (hD : IsCentralSet D) :
    ∃ w : FreeSemigroup (Unit ⊕ Fin 0),
      FreeSemigroup.map (Sum.elim id (fun _ => ())) w ∈ D := by
  let A : ℕ → Finset Unit := fun _ => {()}
  obtain ⟨w, _, hprod⟩ := exists_variableWords_prod_mem_of_isCentralSet A
    (fun _ _ _ => le_rfl) (fun x => ⟨0, by cases x; simp [A]⟩) 0 hD
  refine ⟨w 0, ?_⟩
  have hm : StrictMono (fun i : Fin 1 => (i : ℕ)) := fun _ _ h => h
  simpa using hprod 0 (fun i => (i : ℕ)) (fun _ _ => ()) hm (fun _ i => i.elim0)

-- Color a binary word by whether it contains `true`. Since `w 0 (true)` contains `true` and
-- `w 0 (false)` has the same color, the variable word `w 0` must contain the letter `true`.
example : ∃ w : ℕ → List (Option Bool), some true ∈ w 0 := by
  obtain ⟨w, k, hw, hc⟩ :=
    infinitary_halesJewett (A := Bool) (κ := Bool) fun u => decide (true ∈ u)
  refine ⟨w, ?_⟩
  have hm : StrictMono (fun _ : Fin 1 => (0 : ℕ)) := fun i j h => absurd h (by omega)
  have h1 := hc 1 (fun _ => 0) (fun _ => true) le_rfl hm
  have h0 := hc 1 (fun _ => 0) (fun _ => false) le_rfl hm
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil] at h1 h0
  have hT : true ∈ (w 0).map fun o => o.getD true := List.mem_map.mpr ⟨none, hw 0, rfl⟩
  have hk : k = true := by rw [← h1]; simpa using hT
  rw [hk, decide_eq_true_iff, List.mem_map] at h0
  obtain ⟨o, ho, hoe⟩ := h0
  cases o with
  | none => simp at hoe
  | some b => cases b <;> simp_all

-- With the constant alphabets `{0, 1}` inside `ℕ`, the variable words only use the letters
-- `0` and `1`.
example (c : List ℕ → Fin 3) :
    ∃ w : ℕ → List (Option ℕ), ∀ n x, some x ∈ w n → x ≤ 1 := by
  obtain ⟨w, -, hw, -⟩ := infinitary_halesJewett_increasing_alphabets
    (fun _ => ({0, 1} : Finset ℕ)) monotone_const c
  refine ⟨w, fun n x hx => ?_⟩
  obtain ⟨i, hi⟩ := (hw n).2 x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  omega
