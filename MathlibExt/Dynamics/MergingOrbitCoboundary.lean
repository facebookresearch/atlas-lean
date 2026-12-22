/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.Tactic.Linarith

/-!
# Transfer functions on merging orbits

For a noninjective map, two different starting points can impose competing bounds on the
same future value. The compatibility test below compares finite sums up to a common endpoint.
It uses neither a choice of inverse branches nor any regularity of the transfer function.
-/

public section

open Function Set

namespace MathlibExt.Dynamics

/-- Let `T` be a self-map, with real lower and upper bounds `a ≤ b` on the one-step drop
of a transfer function. Such a function with pointwise bounds `L` and `U` exists exactly
when, for every pair of orbit segments with the same endpoint, the lower sum on the first
minus the upper sum on the second is at most the first starting upper bound minus the
second starting lower bound. The segment lengths are independent and may be zero. -/
theorem exists_transfer_iff_merging_orbits {X : Type*} (T : X → X) (a b L U : X → ℝ)
    (hab : ∀ x, a x ≤ b x) :
    (∃ u : X → ℝ, (∀ x, L x ≤ u x ∧ u x ≤ U x) ∧
      ∀ x, a x ≤ u x - u (T x) ∧ u x - u (T x) ≤ b x) ↔
    ∀ (x y : X) (m n : ℕ), T^[m] x = T^[n] y →
      birkhoffSum T a m x - birkhoffSum T b n y ≤ U x - L y := by
  constructor
  · rintro ⟨u, box, step⟩
    have path (x : X) (m : ℕ) : birkhoffSum T a m x ≤ u x - u (T^[m] x) ∧
        u x - u (T^[m] x) ≤ birkhoffSum T b m x := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [birkhoffSum_succ_apply, birkhoffSum_succ_apply, iterate_succ_apply']
        constructor
        · linarith [ih.1, (step (T^[m] x)).1]
        · linarith [ih.2, (step (T^[m] x)).2]
    intro x y m n meet
    have h := (path x m).1
    rw [meet] at h
    linarith [(path y n).2, (box x).2, (box y).1]
  · intro compat
    let S (x : X) := {v : ℝ | ∃ (y : X) (m n : ℕ), T^[m] x = T^[n] y ∧
      v = L y + birkhoffSum T a m x - birkhoffSum T b n y}
    have start (x : X) : L x ∈ S x := ⟨x, 0, 0, rfl, by simp⟩
    have upper (x : X) : U x ∈ upperBounds (S x) := by
      rintro _ ⟨y, m, n, meet, rfl⟩
      linarith [compat x y m n meet]
    let u (x : X) := sSup (S x)
    have below (x : X) {v : ℝ} (hv : v ∈ S x) : v ≤ u x := le_csSup ⟨_, upper x⟩ hv
    refine ⟨u, fun x => ⟨below x (start x), csSup_le ⟨_, start x⟩ (upper x)⟩, ?_⟩
    intro x
    constructor
    · -- Prepend the edge from x to T x to the first segment.
      suffices u (T x) ≤ u x - a x by linarith
      apply csSup_le ⟨_, start (T x)⟩
      rintro _ ⟨y, m, n, meet, rfl⟩
      have h := below x (v := L y + birkhoffSum T a (m + 1) x - birkhoffSum T b n y)
        ⟨y, m + 1, n, by rw [iterate_succ_apply, meet], rfl⟩
      rw [birkhoffSum_succ_apply'] at h
      linarith
    · apply sub_le_iff_le_add.mpr
      apply csSup_le ⟨_, start x⟩
      rintro _ ⟨y, m, n, meet, rfl⟩
      cases m with
      | zero =>
        -- The first segment is empty: extend the second segment through x.
        change x = T^[n] y at meet
        have h := below (T x) (v := L y + birkhoffSum T a 0 (T x) - birkhoffSum T b (n + 1) y)
          ⟨y, 0, n + 1, by rw [iterate_succ_apply', ← meet]; rfl, rfl⟩
        rw [birkhoffSum_zero_apply, birkhoffSum_succ_apply, ← meet] at h
        rw [birkhoffSum_zero_apply]
        linarith
      | succ m =>
        rw [iterate_succ_apply] at meet
        have h := below (T x) (v := L y + birkhoffSum T a m (T x) - birkhoffSum T b n y)
          ⟨y, m, n, meet, rfl⟩
        rw [birkhoffSum_succ_apply']
        linarith [hab x]

end MathlibExt.Dynamics
