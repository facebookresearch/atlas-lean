/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Lorentzian.Defs
public import Mathlib.Topology.Instances.Matrix

/-!
# Quadratic forms with Lorentzian signature

Linear algebra behind Brändén and Huh, *Lorentzian polynomials*, Lemma 2.5: the reverse
Cauchy–Schwarz description of symmetric matrices with at most one positive eigenvalue, and of
nonsingular ones with exactly one; the propagation of the Lorentzian signature along a connected
family of nonsingular matrices; and the descriptions of strictly Lorentzian and of stable quadratic
forms with nonnegative coefficients through their Hessians.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Lorentzian

set_option autoImplicit false

open MvPolynomial Matrix
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

variable {σ : Type*} [Fintype σ]

theorem StrictLorAt.isUnit [DecidableEq σ] {H : Matrix σ σ ℝ} (hH : H.IsSymm) {u : σ → ℝ}
    (h : StrictLorAt H u) : IsUnit H := by
  sorry

theorem StrictLorAt.atMostOnePos {H : Matrix σ σ ℝ} (hH : H.IsSymm) {u : σ → ℝ}
    (h : StrictLorAt H u) : AtMostOnePos H := by
  sorry

theorem StrictLorAt.of_pos {H : Matrix σ σ ℝ} (hH : H.IsSymm) {u u' : σ → ℝ}
    (h : StrictLorAt H u) (hu' : 0 < bform H u' u') : StrictLorAt H u' := by
  sorry

theorem AtMostOnePos.strictLorAt [DecidableEq σ] {H : Matrix σ σ ℝ} (hH : H.IsSymm)
    (h : AtMostOnePos H)
    (hU : IsUnit H) {u : σ → ℝ} (hu : 0 < bform H u u) : StrictLorAt H u := by
  sorry

/-- A symmetric matrix that is negative semidefinite on a hyperplane has at most one positive
eigenvalue. -/
theorem atMostOnePos_of_nonpos_on_ker {H : Matrix σ σ ℝ} (hH : H.IsSymm) (ℓ : σ → ℝ)
    (h : ∀ v, ℓ ⬝ᵥ v = 0 → bform H v v ≤ 0) : AtMostOnePos H := by
  sorry

theorem isClosed_atMostOnePos : IsClosed {H : Matrix σ σ ℝ | AtMostOnePos H} := by
  sorry

/-- The Lorentzian signature propagates along a connected family of nonsingular symmetric
matrices `F w`, witnessed at `w`. -/
theorem strictLorAt_of_isPreconnected [DecidableEq σ] {K : Set (σ → ℝ)} (hK : IsPreconnected K)
    {F : (σ → ℝ) → Matrix σ σ ℝ} (hF : ContinuousOn F K) (hsym : ∀ w ∈ K, (F w).IsSymm)
    (hunit : ∀ w ∈ K, IsUnit (F w)) (hpos : ∀ w ∈ K, 0 < bform (F w) w w) {w₀ : σ → ℝ}
    (hw₀ : w₀ ∈ K) (h₀ : StrictLorAt (F w₀) w₀) : ∀ w ∈ K, StrictLorAt (F w) w := by
  sorry

theorem hessian_isSymm {n : ℕ} (f : H n 2) : f.hessian.IsSymm := by
  sorry

theorem hessAt_eq_hessian {n : ℕ} (f : H n 2) (w : Fin n → ℝ) : hessAt f.1 w = f.hessian := by
  sorry

theorem bform_hessian_self {n : ℕ} (f : H n 2) (u : Fin n → ℝ) :
    bform f.hessian u u = 2 * eval u f.1 := by
  sorry

/-- **Strictly Lorentzian quadratic forms** (Brändén and Huh, Lemma 2.5): a quadratic form is
strictly Lorentzian exactly when its coefficients are positive and its Hessian has the Lorentzian
signature. -/
theorem mem_strict_two_iff {n : ℕ} (f : H n 2) :
    f ∈ Ŀ n 2 ↔ f ∈ P n 2 ∧ ∃ u, StrictLorAt f.hessian u := by
  sorry

/-- **Stable quadratic forms** (Brändén and Huh, Lemma 2.5): a quadratic form with nonnegative
coefficients is stable exactly when its Hessian has at most one positive eigenvalue. -/
theorem mem_L_two_iff {n : ℕ} (f : H n 2) :
    f ∈ L n 2 ↔ (∀ m, 0 ≤ f.1.coeff m) ∧ AtMostOnePos f.hessian := by
  sorry

end MathlibExt.Combinatorics.Lorentzian
