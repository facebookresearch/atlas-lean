/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Star.Real

/-!
# The geometric mean of nonnegative concave functions is concave

If `g` and `h` are nonnegative concave functions on `Fin d → ℝ`, then `√(g x) * √(h x)` is
concave, stated here as convexity of its negative. The proof combines concavity of `g`, `h` with the
Cauchy–Schwarz inequality `√(a c) + √(b d) ≤ √((a + b)(c + d))` for the two-term geometric mean.

## Main results

* `ConcaveOn.convexOn_neg_sqrt_mul_sqrt`
-/

@[expose] public section

namespace ConcaveOn

/-- For nonnegative concave `g`, `h` on `Fin d → ℝ`, `x ↦ -(√(g x) * √(h x))` is convex. -/
theorem convexOn_neg_sqrt_mul_sqrt
    {d : ℕ}
    (g h : (Fin d → ℝ) → ℝ)
    (hg : ConcaveOn ℝ Set.univ g)
    (hh : ConcaveOn ℝ Set.univ h)
    (g_nonneg : ∀ x, 0 ≤ g x)
    (h_nonneg : ∀ x, 0 ≤ h x) :
    ConvexOn ℝ Set.univ (fun x => -(Real.sqrt (g x) * Real.sqrt (h x))) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hgxy :
      a * g x + b * g y ≤ g (a • x + b • y) := by
    simpa only [smul_eq_mul] using (hg.2 hx hy ha hb hab)
  have hhxy :
      a * h x + b * h y ≤ h (a • x + b • y) := by
    simpa only [smul_eq_mul] using (hh.2 hx hy ha hb hab)
  have hhlin : 0 ≤ a * h x + b * h y :=
    add_nonneg
      (mul_nonneg ha (h_nonneg x))
      (mul_nonneg hb (h_nonneg y))
  have hproduct :
      (a * g x + b * g y) * (a * h x + b * h y) ≤
        g (a • x + b • y) * h (a • x + b • y) := by
    exact
      mul_le_mul hgxy hhxy hhlin
        (g_nonneg (a • x + b • y))
  let p : ℝ :=
    a * (Real.sqrt (g x) * Real.sqrt (h x)) +
      b * (Real.sqrt (g y) * Real.sqrt (h y))
  let q : ℝ :=
    Real.sqrt (g (a • x + b • y)) *
      Real.sqrt (h (a • x + b • y))
  have hcs :
      p ^ 2 ≤
        (a * g x + b * g y) * (a * h x + b * h y) := by
    dsimp [p]
    calc
      (a * (Real.sqrt (g x) * Real.sqrt (h x)) +
            b * (Real.sqrt (g y) * Real.sqrt (h y))) ^ 2 ≤
          (a * Real.sqrt (g x) ^ 2 +
              b * Real.sqrt (g y) ^ 2) *
            (a * Real.sqrt (h x) ^ 2 +
              b * Real.sqrt (h y) ^ 2) := by
        nlinarith [mul_nonneg (mul_nonneg ha hb)
          (sq_nonneg
            (Real.sqrt (g x) * Real.sqrt (h y) -
              Real.sqrt (g y) * Real.sqrt (h x)))]
      _ = (a * g x + b * g y) * (a * h x + b * h y) := by
        rw [Real.sq_sqrt (g_nonneg x), Real.sq_sqrt (g_nonneg y),
          Real.sq_sqrt (h_nonneg x), Real.sq_sqrt (h_nonneg y)]
  have hsquare : p ^ 2 ≤ q ^ 2 := by
    calc
      p ^ 2 ≤
          (a * g x + b * g y) * (a * h x + b * h y) := hcs
      _ ≤ g (a • x + b • y) * h (a • x + b • y) := hproduct
      _ = q ^ 2 := by
        dsimp [q]
        rw [mul_pow, Real.sq_sqrt (g_nonneg (a • x + b • y)),
          Real.sq_sqrt (h_nonneg (a • x + b • y))]
  have hp : 0 ≤ p := by
    dsimp [p]
    exact
      add_nonneg
        (mul_nonneg ha
          (mul_nonneg (Real.sqrt_nonneg (g x)) (Real.sqrt_nonneg (h x))))
        (mul_nonneg hb
          (mul_nonneg (Real.sqrt_nonneg (g y)) (Real.sqrt_nonneg (h y))))
  have hq : 0 ≤ q := by
    dsimp [q]
    exact
      mul_nonneg
        (Real.sqrt_nonneg (g (a • x + b • y)))
        (Real.sqrt_nonneg (h (a • x + b • y)))
  have hgeom : p ≤ q := by
    by_contra hpq'
    have hpq : q < p := lt_of_not_ge hpq'
    have hdiff : 0 < p - q := sub_pos.mpr hpq
    have hsum : 0 < p + q := by
      nlinarith
    have hmul : 0 < (p - q) * (p + q) :=
      mul_pos hdiff hsum
    nlinarith
  have hfinal :
      -(Real.sqrt (g (a • x + b • y)) *
          Real.sqrt (h (a • x + b • y))) ≤
        a * (-(Real.sqrt (g x) * Real.sqrt (h x))) +
          b * (-(Real.sqrt (g y) * Real.sqrt (h y))) := by
    calc
      -(Real.sqrt (g (a • x + b • y)) *
          Real.sqrt (h (a • x + b • y))) = -q := by
            rfl
      _ ≤ -p := neg_le_neg hgeom
      _ = a * (-(Real.sqrt (g x) * Real.sqrt (h x))) +
          b * (-(Real.sqrt (g y) * Real.sqrt (h y))) := by
            dsimp [p]
            ring
  simpa only [smul_eq_mul] using hfinal

end ConcaveOn
