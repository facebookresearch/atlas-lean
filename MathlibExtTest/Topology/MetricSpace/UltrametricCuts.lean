/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.UltrametricCuts
import Mathlib.Tactic.Positivity

namespace MathlibExtTest.Topology.MetricSpace

open MathlibExt.Topology.MetricSpace MathlibExt.Topology.TDA
open scoped _root_.Topology

-- On a discrete space with uniformly positive off-diagonal costs, the pointwise
-- constraints of a constant off-diagonal lower bound can be met simultaneously.
example {X : Type*} [τ : TopologicalSpace X] [DiscreteTopology X] [DecidableEq X]
    (U : X → X → ℝ) (hself : ∀ x, U x x = 0) (hs : ∀ a b, U a b = U b a)
    (h : ∀ a b, a ≠ b → 1 ≤ U a b) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = τ ∧
      @IsUltrametricDist X m.toDist ∧
      ∀ x y, (if x = y then 0 else 1) ≤ m.dist x y ∧ m.dist x y ≤ U x y := by
  have hU (x y : X) : 0 ≤ U x y := by
    by_cases he : x = y
    · simp [he, hself]
    · exact zero_le_one.trans (h x y he)
  have small (x : X) (ε : ℝ) (hε : 0 < ε) : {y | U x y < ε} ∈ 𝓝 x :=
    (isOpen_discrete _).mem_nhds (by simpa [hself] using hε)
  refine (exists_compatible_ultrametric_iff hU hs small (fun x y => if x = y then 0 else 1)).mpr ?_
  have gap (x : X) : ∀ a ∈ ({x} : Set X), ∀ b ∉ ({x} : Set X), 1 ≤ U a b := by
    intro a ha b hb
    change a = x at ha
    subst a
    exact h x b (Ne.symm hb)
  constructor
  · intro x y hxy
    split at hxy
    · exact False.elim (lt_irrefl _ hxy)
    · next he => exact ⟨{x}, rfl, Ne.symm he, by simpa [he] using gap x⟩
  · intro x O _ hx
    exact ⟨{x}, rfl, Set.singleton_subset_iff.mpr hx, 1, zero_lt_one, gap x⟩

-- Every pair is separated by a positive gap but zero has no positive-gap cut
-- inside its singleton. The single-linkage distance therefore gives the wrong topology.
private noncomputable def w : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 / ((n : ℝ) + 1)

private noncomputable def cost (i j : ℕ) : ℝ := if i = j then 0 else max (w i) (w j)

example : (∀ i j, i ≠ j → 0 < slDist cost i j) ∧
    ¬∃ m : MetricSpace ℕ, m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceNat ∧
      @IsUltrametricDist ℕ m.toDist ∧ ∀ i j, 0 ≤ m.dist i j ∧ m.dist i j ≤ cost i j := by
  have pos (n : ℕ) : 0 < w (n + 1) := by rw [w]; positivity
  have nonneg (i : ℕ) : 0 ≤ w i := by cases i with
    | zero => exact le_rfl
    | succ n => exact (pos n).le
  have hc (i j : ℕ) : 0 ≤ cost i j := by
    unfold cost
    split
    · exact le_rfl
    · exact (nonneg i).trans (le_max_left _ _)
  have hs (i j : ℕ) : cost i j = cost j i := by
    simp only [cost, eq_comm (a := j) (b := i), max_comm (w j) (w i)]
  have cut (i j : ℕ) (h : i ≠ j) (hi : 0 < w i) : 0 < slDist cost i j := by
    refine hi.trans_le ((le_slDist_iff_cut hc hs i j hi).mpr ⟨{i}, rfl, Ne.symm h, ?_⟩)
    rintro a rfl b hb
    rw [cost, ite_eq_right (Ne.symm hb)]
    exact le_max_left _ _
  constructor
  · intro i j h
    cases i with
    | succ n => exact cut _ _ h (pos n)
    | zero =>
      rw [slDist_comm]
      cases j with
      | zero => exact False.elim (h rfl)
      | succ n => exact cut _ _ (Ne.symm h) (pos n)
  · have small (i : ℕ) (ε : ℝ) (hε : 0 < ε) : {j | cost i j < ε} ∈ 𝓝 i :=
      (isOpen_discrete _).mem_nhds (by simpa [cost] using hε)
    intro hm
    have hb := ((exists_compatible_ultrametric_iff hc hs small (fun _ _ => 0)).mp hm).2
    obtain ⟨S, hS, hsub, r, hr, hgap⟩ := hb 0 {0} (isOpen_discrete _) rfl
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    have hnS : n + 1 ∉ S := fun hh => Nat.succ_ne_zero n (hsub hh)
    have hle := hgap 0 hS (n + 1) hnS
    rw [cost, ite_eq_right (Nat.succ_ne_zero n).symm, w, max_eq_right (pos n).le] at hle
    exact (not_lt.mpr hle) hn

end MathlibExtTest.Topology.MetricSpace
