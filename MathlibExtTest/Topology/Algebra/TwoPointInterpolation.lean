/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.TwoPointInterpolation

/-- A function algebra that separates points and vanishes nowhere takes the values `0` and `1`
at any two distinct points. -/
example {K X : Type*} [Field K] (A : NonUnitalSubalgebra K (X → K))
    (hsep : (A : Set (X → K)).SeparatesPoints) (hnz : ∀ x, ∃ f ∈ A, f x ≠ 0) {x y : X}
    (hxy : x ≠ y) : ∃ f ∈ A, f x = 0 ∧ f y = 1 :=
  A.exists_mem_apply_eq_apply_eq hsep hnz hxy 0 1

/-- The algebra of all functions `Bool → K` interpolates. -/
example {K : Type*} [Field K] (u v : K) : ∃ f : Bool → K, f false = u ∧ f true = v := by
  obtain ⟨f, -, hf⟩ := (⊤ : NonUnitalSubalgebra K (Bool → K)).exists_mem_apply_eq_apply_eq
    (fun a b hab => ⟨fun c => if c = a then 1 else 0, trivial, by simp [Ne.symm hab]⟩)
    (fun _ => ⟨fun _ => 1, trivial, one_ne_zero⟩) Bool.false_ne_true u v
  exact ⟨f, hf⟩
