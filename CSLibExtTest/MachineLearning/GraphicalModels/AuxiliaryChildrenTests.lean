/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.AuxiliaryChildren
public import CSLibExt.MachineLearning.GraphicalModels.InterveningVsConditioning
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Tests for auxiliary binary children of a Bayesian network

* `auxTable`: for `0 ≤ h ≤ k` the table on `Bool` with `P(true) = h / k` exists, also when
  `k = 0`, so the hypotheses of `BayesNet.expectation_prod_eq_evidence` can be met for every
  family of nonnegative factors with upper bounds.
* The case `k = 0`, where `h = 0` and the child is `false` with probability one.
* A one-node network on `Bool` (a fair coin `X`) with the factor `h(X) = 2` if `X` and `1`
  otherwise and `k = 2`: the expectation `E[h(X)] = 3/2` gives, by the first identity, the
  probability `3/4` that the child takes the value `true`; with the unnormalized
  representation `g = 2 P'`, the second identity gives `E[h(X)] = N₂ / N₁`.
-/

@[expose] public section

namespace Cslib.MachineLearning.AuxiliaryChildrenTests

open Cslib.MachineLearning GraphicalModels Convexity Finset

/-- The distribution on `Bool` giving `true` the weight `h / k` (read as `0` when `k = 0`), for
`0 ≤ h ≤ k`. -/
noncomputable def auxTable (h k : ℝ) (hh : 0 ≤ h) (hk : h ≤ k) : StdSimplex ℝ Bool :=
  InterveningVsConditioning.coin (h / k) (div_nonneg hh (hh.trans hk))
    (by rcases eq_or_lt_of_le (hh.trans hk) with h0 | h0
        · simp [← h0]
        · exact (div_le_one h0).2 hk)

theorem auxTable_true (h k : ℝ) (hh hk) : (auxTable h k hh hk).weights true = h / k :=
  InterveningVsConditioning.coin_true _ _ _

/-- Both identities hold for every family of factors `0 ≤ h_j ≤ k_j`, with the children's tables
`auxTable`. -/
example {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {n m : ℕ} (b : BayesNet α n)
    (B : Fin m → Finset (Fin n)) (h : (j : Fin m) → (B j → α) → ℝ) (k : Fin m → ℝ)
    (hh : ∀ j z, 0 ≤ h j z) (hk : ∀ j z, h j z ≤ k j) (S : Finset (Fin m)) :
    ∑ x, b.joint x * ∏ j ∈ S, h j (fun l => x l) =
      (∑ w with ∀ j ∈ S, w (Fin.natAdd n j) = Sum.inr true,
        (b.addBinaryChildren B fun j z => auxTable (h j z) (k j) (hh j z) (hk j z)).joint w) *
        ∏ j ∈ S, k j :=
  (b.expectation_prod_eq_evidence B _ h k hh hk (fun _ _ => auxTable_true _ _ _ _) S).1

/-- The case `k = 0`: then `h = 0`, the child is `false` with probability one, and the first
identity reads `0 = P'(Y = true) * 0`. -/
example {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {n : ℕ} (b : BayesNet α n)
    (B : Fin 1 → Finset (Fin n)) :
    ∑ x, b.joint x * ∏ j ∈ ({0} : Finset (Fin 1)), (fun (_ : Fin 1) (_ : B 0 → α) => (0 : ℝ))
      j (fun l => x l) =
      (∑ w with ∀ j ∈ ({0} : Finset (Fin 1)), w (Fin.natAdd n j) = Sum.inr true,
        (b.addBinaryChildren B fun _ _ => auxTable 0 0 le_rfl le_rfl).joint w) *
        ∏ j ∈ ({0} : Finset (Fin 1)), (fun _ => (0 : ℝ)) j :=
  (b.expectation_prod_eq_evidence B _ (fun j (_ : B j → α) => (0 : ℝ)) (fun _ => 0)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => auxTable_true _ _ _ _) {0}).1

/-- A fair coin as a one-node network on `Bool`. -/
noncomputable def coinNet : BayesNet Bool 1 where
  pa _ := ∅
  cpt _ _ := StdSimplex.duple (s := 1 / 2) (t := 1 / 2) true false (by norm_num) (by norm_num)
    (by norm_num)

/-- The factor `h(x) = 2` if `x = true` and `1` otherwise, on the single node. -/
noncomputable def coinFactor : (j : Fin 1) → (({(0 : Fin 1)} : Finset (Fin 1)) → Bool) → ℝ :=
  fun _ z => if z ⟨0, mem_singleton_self 0⟩ then 2 else 1

theorem coinFactor_nonneg (j z) : 0 ≤ coinFactor j z := by
  unfold coinFactor; split_ifs <;> norm_num

theorem coinFactor_le (j z) : coinFactor j z ≤ 2 := by
  unfold coinFactor; split_ifs <;> norm_num

/-- The coin network with its child: `Y` is `true` with probability `h(X) / 2`. -/
noncomputable def coinNetChild : BayesNet (Bool ⊕ Bool) 2 :=
  coinNet.addBinaryChildren (fun _ => {0})
    fun j z => auxTable (coinFactor j z) 2 (coinFactor_nonneg j z) (coinFactor_le j z)

theorem coin_expectation : ∑ x, coinNet.joint x * ∏ j ∈ ({0} : Finset (Fin 1)),
    coinFactor j (fun l => x l) = 3 / 2 := by
  rw [Cslib.MachineLearning.GraphicalModels.sum_snoc]
  simp [BayesNet.joint_eq_prod, coinNet, coinFactor, StdSimplex.duple, Fin.snoc,
    Finsupp.single_apply]
  norm_num

/-- The child takes the value `true` with probability `3/4`. -/
theorem coin_child_true :
    ∑ w with ∀ j ∈ ({0} : Finset (Fin 1)), w (Fin.natAdd 1 j) = Sum.inr true,
      coinNetChild.joint w = 3 / 4 := by
  have h := (coinNet.expectation_prod_eq_evidence (fun _ => {0})
    (fun j z => auxTable (coinFactor j z) 2 (coinFactor_nonneg j z) (coinFactor_le j z))
    coinFactor (fun _ => 2)
    coinFactor_nonneg coinFactor_le (fun _ _ => auxTable_true _ _ _ _) {0}).1
  rw [coin_expectation, prod_singleton] at h
  change 3 / 2 = (∑ w with ∀ j ∈ ({0} : Finset (Fin 1)), w (Fin.natAdd 1 j) = Sum.inr true,
      coinNetChild.joint w) * 2 at h
  linarith

/-- With the unnormalized representation `g = 2 P'`, the expectation is `N₂ / N₁`. -/
example : (3 / 2 : ℝ) =
    (∑ w, 2 * coinNetChild.joint w *
      ∏ j ∈ ({0} : Finset (Fin 1)), if w (Fin.natAdd 1 j) = Sum.inr true then 2 else 0) /
      ∑ w, 2 * coinNetChild.joint w := by
  have h := (coinNet.expectation_prod_eq_evidence (fun _ => {0})
    (fun j z => auxTable (coinFactor j z) 2 (coinFactor_nonneg j z) (coinFactor_le j z))
    coinFactor (fun _ => 2)
    coinFactor_nonneg coinFactor_le (fun _ _ => auxTable_true _ _ _ _) {0}).2
    (fun w => 2 * coinNetChild.joint w) (fun w => by
      rw [← mul_sum, coinNetChild, BayesNet.sum_joint]
      ring)
  rw [coin_expectation] at h
  exact h

end Cslib.MachineLearning.AuxiliaryChildrenTests
