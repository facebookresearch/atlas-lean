/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.SampledEventSedimentLoad
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! # Sampled runoff: unequal durations and missing observations -/

open Domains.EarthScience Set

-- With all readings present, the mass in the field record is the complete-record estimate.
example (n : ℕ) (hn : 0 < n) (t : ℕ → ℝ) (ht : StrictMonoOn t (Iic n)) (q c : ℕ → ℝ)
    (hq : ∀ i < n, 0 ≤ q i) (hc : ∀ i < n, 0 ≤ c i) :
    let V := ∑ i ∈ Finset.range n, q i * (t (i + 1) - t i)
    let M := (sampledEventSedimentLoad n hn t ht q c hq hc).val
    (sampledRunoffRecord n t ht q (fun i => some (c i)) hq
      (by simpa using hc)).val = some (V, M, if 0 < V then some (M / V) else none) := by
  intro V M
  have h := (sampledRunoffRecord n t ht q (fun i => some (c i)) hq (by simpa using hc)).property
  simp only [reduceCtorEq, and_false, exists_false, ite_false] at h
  exact h (fun _ => 0)

-- Over 10 s and 30 s the two volumes are 2 and 3 m³, not equal weights.
example :
    let t : ℕ → ℝ := fun i => 10 * (i : ℝ) ^ 2
    let q : ℕ → ℝ := fun i => if i = 0 then 0.2 else 0.1
    let c : ℕ → ℝ := fun i => if i = 0 then 0.10 else 0.02
    let ht : StrictMonoOn t (Iic 2) := by
      intro i hi j hj hij
      simp only [mem_Iic] at hi hj
      interval_cases i <;> interval_cases j <;> norm_num [t] at *
    let hq : ∀ i < 2, 0 ≤ q i := by intro i hi; interval_cases i <;> norm_num [q]
    let hc : ∀ i < 2, 0 ≤ c i := by intro i hi; interval_cases i <;> norm_num [c]
    (sampledEventSedimentLoad 2 (by decide) t ht q c hq hc).val = 0.26 ∧
      (sampledRunoffRecord 2 t ht q (fun i => some (c i)) hq (by simpa using hc)).val =
        some (5, 0.26, some 0.052) := by
  intro t q c ht hq hc
  constructor
  · rw [(sampledEventSedimentLoad 2 _ t ht q c hq hc).property.1]
    norm_num [Finset.sum_range_succ, t, q, c]
  · have h := (sampledRunoffRecord 2 t ht q (fun i => some (c i)) hq (by simpa using hc)).property
    norm_num [Finset.sum_range_succ, t, q, c] at h ⊢
    exact h

-- Only the wet second row has a concentration. The dry first row adds no mass or volume.
example :
    let q : ℕ → ℝ := fun i => i
    let c : ℕ → Option ℝ := fun i => if i = 0 then none else some 3
    let hq : ∀ i < 2, 0 ≤ q i := by simp [q]
    let hc : ∀ i < 2, ∀ x, c i = some x → 0 ≤ x := by
      intro i hi
      interval_cases i <;> norm_num [c]
    (sampledRunoffRecord 2 Nat.cast (Nat.strictMono_cast.strictMonoOn _) q c hq hc).val =
      some (1, 3, some 3) := by
  intro q c hq hc
  have h := (sampledRunoffRecord 2 Nat.cast (Nat.strictMono_cast.strictMonoOn _) q c hq hc).property
  norm_num [Finset.range_add_one, q, c, Finset.sum_insert] at h
  exact h

-- An absent concentration at positive discharge makes the estimate unavailable.
example : (sampledRunoffRecord 1 (fun i => i) (Nat.strictMono_cast.strictMonoOn _)
    (fun _ => 1) (fun _ => none) (by simp) (by simp)).val = none := by
  have h := (sampledRunoffRecord 1 (fun i => i) (Nat.strictMono_cast.strictMonoOn _)
    (fun _ => 1) (fun _ => none) (by simp) (by simp)).property
  simpa [Finset.sum_range_succ] using h

-- Any number of dry rows, including the empty period: no concentration is reported.
example (n : ℕ) : (sampledRunoffRecord n (fun i => i) (Nat.strictMono_cast.strictMonoOn _)
    (fun _ => 0) (fun _ => none) (by simp) (by simp)).val = some (0, 0, none) := by
  have h := (sampledRunoffRecord n (fun i => i) (Nat.strictMono_cast.strictMonoOn _)
    (fun _ => 0) (fun _ => none) (by simp) (by simp)).property
  simpa using h
