/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.LSHIndex
import Mathlib.Tactic.NormNum

/-!
# Tests for the locality-sensitive hashing index

* With the cutoff `0` the index answers nothing, and every answer it gives is a point of `P`
  within distance `c * r` of the query.
* A query that is itself the only point of `P` is found by one table with a constant hash, and
  that answer is a valid approximate near-neighbour response.
* The standard parameters for one point with `p₁ = 1/2` and `p₂ = 1/4`: `ρ = 1/2`, `k = 0` and
  `L = 2`. The standard index then finds the query when it is the only point.
-/

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.LocalitySensitiveHashing

variable {Ω X Y : Type*}

-- With the cutoff `0` the index answers nothing.
example [MetricSpace X] [DecidableEq Y] (g : Ω → X → Y) {L : ℕ} (r c : ℝ) (P : Finset X)
    (ω : Fin L → Ω) (q : X) : lshQuery g 0 r c P ω q = none := by
  simp [lshQuery]

-- Every answer is within distance `c * r` of the query.
example [MetricSpace X] [DecidableEq Y] (g : Ω → X → Y) {L : ℕ} (T : ℕ) (r c : ℝ)
    (P : Finset X) (ω : Fin L → Ω) (q : X) (p : ↥P) (h : lshQuery g T r c P ω q = some p) :
    dist q (p : X) ≤ c * r := by
  simpa using List.find?_some h

-- A query that is the only point of `P` is found as soon as there are a table and a candidate
-- to look at.
private theorem lshQuery_singleton [MetricSpace X] [DecidableEq Y] (g : Ω → X → Y) {L T : ℕ}
    (hL : 0 < L) (hT : 0 < T) (q : X) (r c : ℝ) (hrc : 0 ≤ c * r) (ω : Fin L → Ω) :
    lshQuery g T r c {q} ω q = some ⟨q, Finset.mem_singleton_self q⟩ := by
  have ha : ({q} : Finset X).attach = {⟨q, Finset.mem_singleton_self q⟩} :=
    Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_attach _ _, fun x _ => Subtype.ext (Finset.mem_singleton.1 x.2)⟩
  have hl : ({q} : Finset X).attach.toList = [⟨q, Finset.mem_singleton_self q⟩] := by
    rw [ha, Finset.toList_singleton]
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  simp [lshQuery, hl, hrc, List.finRange_succ]

-- That answer is a valid approximate near-neighbour response.
example [MetricSpace X] (q : X) (r : Set.Ioi (0 : ℝ)) (c : Set.Ioi (1 : ℝ)) :
    IsApproximateNearNeighborResponse {q} r c q
      (lshQuery (fun (_ : Unit) (_ : X) => ()) 1 r c {q} (fun _ : Fin 1 => ()) q) := by
  have hr := r.2
  have hc := c.2
  have hrc : 0 ≤ (c : ℝ) * r := by
    simp only [Set.mem_Ioi] at hr hc
    positivity
  rw [lshQuery_singleton _ one_pos one_pos q r c hrc]
  exact fun _ => ⟨⟨q, Finset.mem_singleton_self q⟩, rfl, by simpa using hrc⟩

-- The standard parameters for one point with `p₁ = 1/2` and `p₂ = 1/4`.
example : lshRho (1 / 2) (1 / 4) = 1 / 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [lshRho, one_div, inv_inv]
  rw [h4]
  field_simp

example : lshK 1 (1 / 4) = 0 := by
  simp [lshK]

example : lshL 1 (1 / 2) (1 / 4) = 2 := by
  simp [lshL]

-- The standard index finds the query when it is the only point.
example [MetricSpace X] [DecidableEq Y] (h : Ω → X → Y) (q : X) (r c : ℝ) (hrc : 0 ≤ c * r)
    (ω : Fin (lshL ({q} : Finset X).card (1 / 2) (1 / 4)) →
      Fin (lshK ({q} : Finset X).card (1 / 4)) → Ω) :
    lshIndexQuery h (1 / 2) (1 / 4) r c {q} ω q = some ⟨q, Finset.mem_singleton_self q⟩ := by
  have hL : 0 < lshL ({q} : Finset X).card (1 / 2) (1 / 4) := by
    rw [Finset.card_singleton]
    simp [lshL]
  exact lshQuery_singleton _ hL (by omega) q r c hrc ω
