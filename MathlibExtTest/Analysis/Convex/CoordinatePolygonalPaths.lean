/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.CoordinatePolygonalPaths
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

open Set Metric CoordinatePolygonalPath

-- A positive-duration return path, rather than just the empty chain, when the endpoints agree.
private theorem out_and_back {d : ℕ} [NeZero d] {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {x : Fin d → ℝ} (hx : x ∈ U) : Legs U 2 x x := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU x hx
  let y := Function.update x 0 (x 0 + r / 2)
  have hy : y ∈ ball x r := by
    apply (dist_pi_lt_iff hr).mpr; intro i; by_cases h : i = 0
    · subst i; simpa [y, abs_of_pos hr] using half_lt_self hr
    · simp [y, Function.update_of_ne h, hr]
  have hxy : x ≠ y := by
    intro he; have h := congrFun he 0; simp [y, hr.ne'] at h
  have hs := ((convex_ball x r).segment_subset (Metric.mem_ball_self hr) hy).trans hb
  have hco (j : Fin d) (hj : j ≠ 0) : x j = y j := by simp [y, Function.update_of_ne hj]
  exact ⟨y, ⟨x, ⟨rfl, hx⟩, hxy, hs, 0, hco⟩, hxy.symm, segment_symm ℝ y x ▸ hs,
    0, fun j hj => (hco j hj).symm⟩

-- Jiří Lebl, Basic Analysis II, v6.3, §9.3, Exercise 9.3.9, p. 89, https://www.jirka.org/ra/.
-- The affine pieces have actual nonzero derivatives, including one-sided derivatives at the ends.
example {d : ℕ} [NeZero d] {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hp : IsPathConnected U)
    {x y : Fin d → ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : ℝ → (Fin d → ℝ), Continuous g ∧ g 0 = x ∧ g n = y ∧
      MapsTo g (Icc 0 n) U ∧ ∀ k : ℕ, k < n → ContDiffOn ℝ ⊤ g (Icc (k : ℝ) (k + 1)) ∧
        ∃ v ≠ 0, ∀ t ∈ Icc (k : ℝ) (k + 1),
        HasDerivWithinAt g v (Icc (k : ℝ) (k + 1)) t := by
  obtain ⟨n, hpos, hn⟩ : ∃ n > 0, Legs U n x y := by
    rcases eq_or_ne x y with rfl | hne
    · exact ⟨2, by decide, out_and_back hU hx⟩
    · obtain ⟨n, hn⟩ := (joinedIn_iff hU x y).mp (hp.joinedIn x hx y hy)
      cases n with
      | zero => exact (hne hn.1).elim
      | succ n => exact ⟨_, Nat.succ_pos _, hn⟩
  obtain ⟨g, hc, h0, h1, hmem, ha⟩ := hn.parametrize
  refine ⟨n, hpos, g, hc, h0, h1, hmem, fun k hk => ?_⟩
  obtain ⟨v, hv, -, he⟩ := ha k hk
  have hs : ContDiff ℝ ⊤ (fun t : ℝ => g k + (t - k) • v) := by fun_prop
  refine ⟨hs.contDiffOn.congr he, v, hv, fun t ht => ?_⟩
  have hd : HasDerivAt (fun s : ℝ => g k + (s - k) • v) v t := by
    simpa using (((hasDerivAt_id t).sub_const (k : ℝ)).smul_const v).const_add (g k)
  exact hd.hasDerivWithinAt.congr he (he t ht)

-- Both parts of leastness: a two-leg path exists in the unit square, but one leg cannot suffice.
example : Legs (Icc (0 : Fin 2 → ℝ) 1) 2 0 1 ∧ ¬ Legs (Icc (0 : Fin 2 → ℝ) 1) 1 0 1 := by
  have h := least_legs (x := (0 : Fin 2 → ℝ)) (y := 1)
    (U := Icc 0 1) (by rw [uIcc_of_le zero_le_one])
  have hc : IsLeast {n : ℕ | Legs (Icc (0 : Fin 2 → ℝ) 1) n 0 1} 2 := by simpa using h
  exact ⟨hc.1, fun h => (by decide : ¬ 2 ≤ 1) (hc.2 h)⟩

-- Openness cannot be discarded: the diagonal is even convex, but it contains no nonconstant
-- axis-parallel segment, so its origin is not axis-connected to (1,1).
private abbrev D : Set (Fin 2 → ℝ) := {x | x 0 = x 1}

example : JoinedIn D 0 1 ∧ ¬ ∃ n, Legs D n 0 1 := by
  have hcv : Convex ℝ D := by
    intro a ha b hb s t _ _ _; change s * a 0 + t * b 0 = s * a 1 + t * b 1; rw [ha, hb]
  have h0 : (0 : Fin 2 → ℝ) ∈ D := rfl
  refine ⟨(hcv.isPathConnected ⟨0, h0⟩).joinedIn _ h0 _ rfl, ?_⟩
  rintro ⟨n, hn⟩; cases n with
  | zero => exact zero_ne_one hn.1
  | succ n =>
    obtain ⟨z, -, hne, hs, i, hi⟩ := hn
    have hz : z 0 = z 1 := hs (left_mem_segment ..)
    apply hne; funext j; fin_cases i
    · have h := hi 1 (by decide); fin_cases j <;> simpa [hz] using h
    · have h := hi 0 (by decide); fin_cases j <;> simpa [← hz] using h
