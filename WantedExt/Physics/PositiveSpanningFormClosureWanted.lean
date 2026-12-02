/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Positive spanning sets and first-order form closure -/

open Matrix Set

namespace WantedExt.Physics

/-- For vectors `a 0, …, a (j - 1)` of `ℝⁿ`, written `Fin n → ℝ`, let `F` be the `n × j` matrix with
columns `a i` and let `pos a = {∑ i, k i • a i | k i ≥ 0 for all i}` be their positive span. Then:

1. (linear test) `pos a = univ` if and only if `F.rank = n` and `F *ᵥ k = 0` for some `k` with every
   `k i > 0`;
2. (dual test) `pos a = univ` if and only if the only `c` with `0 ≤ a i ⬝ᵥ c` for every `i` is
   `c = 0`;
3. (counting) for `n > 0`, if `pos a = univ` then `j ≥ n + 1`, and `n + 1` vectors suffice: for
   every `n > 0`, the vectors `e₁, …, eₙ, -(e₁ + ⋯ + eₙ)` of `ℝⁿ`, in this order, have positive
   span `univ`.

In grasping, a body touched at stationary frictionless point contacts with contact wrenches
`ℱ₁, …, ℱⱼ` admits only the twists `V` with `ℱᵢ ⬝ᵥ V ≥ 0` to first order, and is in first-order
form closure when only `V = 0` is admitted. By item 2 this means that the contact wrenches have
positive span the whole wrench space, `ℝ³` for planar and `ℝ⁶` for spatial bodies, and by item 3
at least `4` contacts are needed for a planar body and `7` for a spatial one.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge
University Press (2017), Chapter 12: Definition 12.1 and fact 2 (pp. 462–463) and Section 12.1.7
(first-order form closure). -/
public theorem_wanted positiveSpan_formClosure :
    let pos : (n j : ℕ) → (Fin j → Fin n → ℝ) → Set (Fin n → ℝ) := fun n j a =>
      {x | ∃ k : Fin j → ℝ, (∀ i, 0 ≤ k i) ∧ x = ∑ i, k i • a i}
    (∀ (n j : ℕ) (a : Fin j → Fin n → ℝ),
      (pos n j a = univ ↔
        (Matrix.of fun r i => a i r).rank = n ∧ ∃ k : Fin j → ℝ, (∀ i, 0 < k i) ∧
          (Matrix.of fun r i => a i r) *ᵥ k = 0) ∧
      (pos n j a = univ ↔ ∀ c : Fin n → ℝ, (∀ i, 0 ≤ a i ⬝ᵥ c) → c = 0) ∧
      (0 < n → pos n j a = univ → n + 1 ≤ j)) ∧
    ∀ n : ℕ, 0 < n →
      pos n (n + 1) (fun i => if h : (i : ℕ) < n then Pi.single ⟨i, h⟩ 1 else fun _ => -1) = univ

end WantedExt.Physics
