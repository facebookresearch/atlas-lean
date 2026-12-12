/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The cone-infimum construction in `exists_lipschitz_approx_iff` adapts the proof of
`LipschitzOnWith.extend_real` in `Mathlib/Topology/MetricSpace/Lipschitz.lean` (Mathlib).
Copyright (c) 2018 Rohan Mitta. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Rohan Mitta, Kevin Buzzard, Alistair Tucker, Johannes Hölzl, Yury Kudryashov.
-/

module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Sharp uniform approximation by functions with a prescribed Lipschitz constant

A pair of points can obstruct a given approximation error. For real-valued functions this
pairwise test is also sufficient. Applied to the square root on the unit interval, it gives
both the optimal error and an approximant attaining it, for every Lipschitz budget.
-/

public section

open Set
open scoped NNReal
namespace MathlibExt.Approximation

/-- **A pairwise inequality characterizes uniform approximation with a fixed Lipschitz constant.**
For a real function $f$ on a pseudometric space, a $K$-Lipschitz approximant with uniform error
at most $e$ exists exactly when $f(x)-f(y)\le Kd(x,y)+2e$ for every pair of points.
No boundedness or continuity of $f$ is assumed.

Source: proved here. The construction adapts the cones in Mathlib's `LipschitzOnWith.extend_real`.
For the related qualitative example see Jiří Lebl, *Basic Analysis I*, v6.3, §6.2,
Exercise 6.2.18(a), p. 245, https://www.jirka.org/ra/, formalized in #32973. -/
theorem exists_lipschitz_approx_iff {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) (K : ℝ≥0)
    (e : ℝ) : (∃ g : X → ℝ, LipschitzWith K g ∧ ∀ x, |g x - f x| ≤ e) ↔
      ∀ x y, f x - f y ≤ K * dist x y + 2 * e := by
  constructor
  · rintro ⟨g, hg, h⟩ x y
    linarith [(abs_sub_le_iff.mp (h x)).2, (abs_sub_le_iff.mp (h y)).1, hg.le_add_mul x y]
  · intro h
    let cone (x y : X) := f y + e + K * dist x y
    let g (x : X) := ⨅ y, cone x y
    have lower (x y : X) : f x - e ≤ cone x y := by dsimp [cone]; linarith [h x y]
    have bounded (x : X) : BddBelow (range (cone x)) := by
      refine ⟨f x - e, ?_⟩
      rintro _ ⟨y, rfl⟩; exact lower x y
    refine ⟨g, LipschitzWith.of_le_add_mul K fun x y ↦ ?_, fun x ↦ ?_⟩
    · have : Nonempty X := ⟨x⟩
      apply sub_le_iff_le_add.mp
      apply le_ciInf
      intro z
      have H := ciInf_le (bounded x) z
      have T : (K : ℝ) * dist x z ≤ (K : ℝ) * (dist x y + dist y z) :=
        mul_le_mul_of_nonneg_left (dist_triangle x y z) K.2
      change g x - K * dist x y ≤ cone y z
      change g x ≤ cone x z at H
      rw [mul_add] at T
      exact sub_le_iff_le_add.mpr <| H.trans <| by
        simpa only [cone, add_assoc, add_left_comm, add_comm] using
          add_le_add_right T (f z + e)
    · have : Nonempty X := ⟨x⟩
      have lo : f x - e ≤ g x := le_ciInf (lower x)
      have hi : g x ≤ f x + e := by simpa [g, cone] using ciInf_le (bounded x) x
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private theorem sqrt_approx_iff_quadratic (K : ℝ≥0) (e : ℝ) :
    (∃ g : Icc (0 : ℝ) 1 → ℝ, LipschitzWith K g ∧ ∀ x, |g x - Real.sqrt x| ≤ e) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, t ≤ K * t ^ 2 + 2 * e := by
  rw [exists_lipschitz_approx_iff]
  constructor
  · intro h t ht
    have ht' : t ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [ht.1, ht.2]⟩
    have H := h ⟨t ^ 2, ht'⟩ ⟨0, by simp⟩
    simpa [Subtype.dist_eq, Real.dist_eq, Real.sqrt_sq ht.1, abs_of_nonneg (sq_nonneg t)] using H
  · intro h x y
    have he := h 0 (by simp)
    have hx := Real.sqrt_le_one.mpr x.2.2
    have hsy := Real.sqrt_nonneg (y : ℝ)
    have hxy : dist x y = |(x : ℝ) - y| := rfl
    rw [hxy]
    by_cases hle : (y : ℝ) ≤ x
    · have hdiff := sub_nonneg.mpr (Real.sqrt_le_sqrt hle)
      have hs := h (Real.sqrt x - Real.sqrt y) ⟨hdiff, by linarith⟩
      have hsq : (Real.sqrt x - Real.sqrt y) ^ 2 ≤ (x : ℝ) - y := by
        nlinarith [Real.sq_sqrt x.2.1, Real.sq_sqrt y.2.1, mul_nonneg hsy hdiff]
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hs.trans (add_le_add_left (mul_le_mul_of_nonneg_left hsq K.2) _)
    · have hneg := sub_nonpos.mpr (Real.sqrt_le_sqrt (le_of_not_ge hle))
      have he' : 0 ≤ 2 * e := by simpa using he
      exact hneg.trans (add_nonneg (mul_nonneg K.2 (abs_nonneg _)) he')

/-- **The best uniform Lipschitz approximation error for the square root has two exact regimes.**
Among all real functions on $[0,1]$ with Lipschitz constant at most $K\ge0$, the least attainable
uniform error in approximating $\sqrt{x}$ is $(1-K)/2$ for $K\le1/2$ and $1/(8K)$ otherwise.
The endpoint $K=0$ gives the best constant approximation error $1/2$.

Source: proved here. Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.18(a), p. 245,
https://www.jirka.org/ra/, asks for a qualitative sequence, as formalized in #32973. The sharp
error for each prescribed constant and its attainment are derived here. -/
theorem sqrt_lipschitz_approx_iff (K : ℝ≥0) (e : ℝ) :
    (∃ g : Icc (0 : ℝ) 1 → ℝ, LipschitzWith K g ∧ ∀ x, |g x - Real.sqrt x| ≤ e) ↔
      (if (K : ℝ) ≤ 1 / 2 then (1 - (K : ℝ)) / 2 else 1 / (8 * (K : ℝ))) ≤ e := by
  rw [sqrt_approx_iff_quadratic]
  split_ifs with hK
  · constructor
    · intro h; have H := h 1 (by simp); norm_num at H; linarith
    · intro he t ht
      have htK : (K : ℝ) * t ≤ (K : ℝ) := by simpa using mul_le_mul_of_nonneg_left ht.2 K.2
      have hprod := mul_nonneg (sub_nonneg.mpr ht.2)
        (show 0 ≤ 1 - (K : ℝ) * (1 + t) by rw [mul_add, mul_one]; linarith)
      nlinarith only [hprod, he]
  · have hpos : 0 < (K : ℝ) := by linarith
    have hn : (K : ℝ) ≠ 0 := hpos.ne'
    constructor
    · intro h
      have H := h (1 / (2 * K)) ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
      field_simp [hn] at H ⊢
      nlinarith
    · intro he t _
      have h1 := (div_le_iff₀ (by positivity : 0 < 8 * (K : ℝ))).mp he
      apply le_of_mul_le_mul_left (a := (4 : ℝ) * K) _ (by positivity)
      nlinarith only [sq_nonneg (2 * (K : ℝ) * t - 1), h1]

end MathlibExt.Approximation
