/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.VOLE
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Cslib.Crypto.Protocols.VOLE

open scoped BigOperators ENNReal

-- Exhaust the eight coin triples. The expected q flips v just when u and Δ are both 1.
-- Read each role twice, interleaved, from the same sample.
example (u v Δ : ZMod 2) :
    let c := Correlation.ofCoins (fun _ : Fin 1 => u) (fun _ => v) Δ
    let q := if u = 1 ∧ Δ = 1 then 1 - v else v
    [(c.sender.1 0, c.sender.2 0), (c.receiver.1, c.receiver.2 0),
      (c.sender.1 0, c.sender.2 0), (c.receiver.1, c.receiver.2 0)] =
        [(u, v), (Δ, q), (u, v), (Δ, q)] := by
  dsimp only
  simp only [Correlation.ofCoins_sender, Correlation.ofCoins_receiver]
  fin_cases u <;> fin_cases v <;> fin_cases Δ <;> decide

-- The two length-one binary vectors and the key give 2 * 2 * 2 equally likely outcomes.
example (u v Δ : ZMod 2) :
    Correlation.sample (ZMod 2) 1
      (Correlation.ofCoins (fun _ => u) (fun _ => v) Δ) = (8 : ℝ≥0∞)⁻¹ := by
  rw [Correlation.sample_apply]
  norm_num [Fintype.card_prod, Fintype.card_fun, ZMod.card]

-- No vector coordinates are sampled at length zero, but each global key is still possible.
example (Δ : ZMod 2) :
    let empty : Fin 0 → ZMod 2 := 0
    let c := Correlation.ofCoins empty empty Δ
    c.sender = (empty, empty) ∧ c.receiver = (Δ, empty) ∧
      Correlation.sample (ZMod 2) 0 c = (2 : ℝ≥0∞)⁻¹ := by
  dsimp only
  simp only [Correlation.ofCoins_sender, Correlation.ofCoins_receiver, Prod.mk.injEq, true_and]
  refine ⟨Subsingleton.elim _ _, ?_⟩
  rw [Correlation.sample_apply]
  norm_num [Fintype.card_prod, Fintype.card_fun, ZMod.card]

private def u₅ : Fin 2 → ZMod 5 := ![1, 3]
private def v₅ : Fin 2 → ZMod 5 := ![2, 1]
private def x₅ : Fin 2 → ZMod 5 := ![4, 2]
private def q₅ : Fin 2 → ZMod 5 := ![1, 3]
private def k₅ : Fin 2 → ZMod 5 := ![3, 4]
private def weights : Fin 2 → ZMod 5 := ![1, 2]

-- q = (2 + 4, 1 + 12) mod 5. Check both views before any correction.
example : (Correlation.ofCoins u₅ v₅ 4).sender = (u₅, v₅) ∧
    (Correlation.ofCoins u₅ v₅ 4).receiver = (4, q₅) := by
  simp only [Correlation.ofCoins_sender, Correlation.ofCoins_receiver, Prod.mk.injEq, true_and]
  funext i
  fin_cases i <;> decide

-- d = (3, -1) and q + 4 • d = (1 + 12, 3 - 4) mod 5.
-- These exact key values are checked without the correction correctness theorem.
example : correctedKey (4 : ZMod 5) q₅ (x₅ - u₅) = k₅ := by
  funext i
  rw [correctedKey_apply]
  fin_cases i <;> decide

-- Directly check the two openings, then the opening of the combination (3, 4, 1).
example (i : Fin 2) : IsAuthenticated 4 (x₅ i) (v₅ i) (k₅ i) := by
  rw [isAuthenticated_iff]
  fin_cases i <;> decide

example :
    (∑ i, weights i • x₅ i) = 3 ∧ (∑ i, weights i • v₅ i) = 4 ∧
    (∑ i, weights i • k₅ i) = 1 ∧ IsAuthenticated (4 : ZMod 5) 3 4 1 := by
  rw [isAuthenticated_iff]
  simp only [Fin.sum_univ_two]
  decide

example : ¬ IsAuthenticated (4 : ZMod 5) 2 4 1 := by
  rw [isAuthenticated_iff]
  decide

-- An empty combination authenticates the zero value with zero tag and zero key.
example (a x m k : Fin 0 → ZMod 5) :
    IsAuthenticated 4 (∑ i, a i • x i) (∑ i, a i • m i) (∑ i, a i • k i) := by
  simp [isAuthenticated_iff]

-- Client: apply the two public laws to a whole witness and then open its weighted sum.
example :
    let c := Correlation.ofCoins u₅ v₅ 4
    let k := correctedKey c.receiver.1 c.receiver.2 (x₅ - c.sender.1)
    IsAuthenticated c.receiver.1 (∑ i, weights i • x₅ i) (∑ i, weights i • c.sender.2 i)
      (∑ i, weights i • k i) := by
  dsimp only
  exact isAuthenticated_sum_smul Finset.univ _ x₅ _ _ weights fun i _ =>
    Correlation.isAuthenticated_correctedKey (Correlation.ofCoins u₅ v₅ 4) x₅ i

end Cslib.Crypto.Protocols.VOLE
