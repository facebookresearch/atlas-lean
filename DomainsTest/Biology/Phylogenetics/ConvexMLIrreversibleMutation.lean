/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.ConvexMLIrreversibleMutation
import Mathlib.Tactic.Linarith

/-! Boundary cases for the observed-transition likelihood. -/

@[expose] public section

open Domains.Biology.Phylogenetics.ConvexML

-- At exposure zero a fresh mutation is impossible, but a retained mutation is certain.
example (q : PMF ℕ) (j : ℕ) :
    transition q none (some j) 0 = 0 ∧ transition q (some j) (some j) 0 = 1 := by
  simp [transition]

-- A positive-length path consisting of two edges uses their sum, not just the last edge.
example (q : PMF ℕ) (l : Bool → ℝ) (c : ℝ) :
    likelihood q (fun _ : Unit => (⟨{false, true}, none, some 0⟩ : Observation Bool)) c l =
      (1 - Real.exp (-(c * (l false + l true)))) * (q 0).toReal := by
  simp [likelihood, transition, pathLength]

-- An incompatible reconstructed transition has zero likelihood even at positive depth.
example (q : PMF ℕ) (l : Bool → ℝ) :
    likelihood q (fun _ : Unit => (⟨{true}, some 0, none⟩ : Observation Bool)) 1 l = 0 := by
  simp [likelihood, transition]

-- One cut and one uncut give a positive-depth optimum: exp(-t) * (1 - exp(-t))
-- is maximized when exp(-t) = 1/2. Normalize this actual fitted tree, not an assumed fit.
example (q : PMF ℕ) :
    let p := fun i : Bool => ({i} : Finset Bool)
    let o := fun i : Bool => (⟨p i, none, if i then some 0 else none⟩ : Observation Bool)
    IsMaxOn (fun z : ℝ × (Bool → ℝ) => likelihood q o z.1 z.2) (unitParameters p)
      (Real.log 2, fun _ => 1) := by
  intro p o
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf : Chronogram p (Real.log 2) (fun _ => Real.log 2) :=
    ⟨ht.le, fun _ => ht.le, by simp [pathLength, p]⟩
  have ev {l : Bool → ℝ} {d : ℝ} (h : Chronogram p d l) : likelihood q o 1 l =
      (1 - Real.exp (-d)) * (q 0).toReal * Real.exp (-d) := by
    have hd (v : Bool) : l v = d := by simpa [pathLength, p] using h.2.2 v
    simp [likelihood, o, p, transition, pathLength, hd]
  have hm : IsMaxOn (likelihood q o 1) {l | ∃ d, Chronogram p d l} (fun _ => Real.log 2) := by
    refine isMaxOn_iff.2 fun l ⟨d, h⟩ => ?_
    rw [ev h, ev hf, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := q 0)) (sq_nonneg (Real.exp (-d) - 1 / 2))]
  have hn := (normalize_isMaxOn_iff p q o hf ht).2.mp hm
  have heq : (Real.log 2)⁻¹ • (fun _ : Bool => Real.log 2) = fun _ => 1 := by
    funext i
    exact inv_mul_cancel₀ ht.ne'
  rwa [heq] at hn
