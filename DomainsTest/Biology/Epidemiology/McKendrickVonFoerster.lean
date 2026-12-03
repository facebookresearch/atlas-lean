/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.McKendrickVonFoerster

/-!
# Tests for the McKendrick–von Foerster equation along characteristics
-/

namespace DomainsTest.Biology.Epidemiology.McKendrickVonFoerster

open MeasureTheory Set
open Domains.Biology.Epidemiology.McKendrickVonFoerster

/-- The characteristic integral of a constant balance term `c` over a segment of duration `h` is
`c h`. -/
example (c t a h : ℝ) : charIntegral (fun _ _ => c) t a h = c * h := by
  simp [charIntegral, mul_comm]

/-- The characteristic integral reads the balance term along the line `a' - t' = a - t`: for
`f(s, x) = x - s`, constant on that line, it is `(a - t) h`. -/
example (t a h : ℝ) : charIntegral (fun s x => x - s) t a h = (a - t) * h := by
  simp only [charIntegral, show ∀ s, a - t + s - s = a - t from fun s => by ring]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Every balance term that is constant in time and age is integrable along characteristics, so
the explicit formula is a solution: a non-vacuity witness for `IsSolution`. -/
example (T c : ℝ) (u₀ b : ℝ → ℝ) :
    IsSolution T (fun _ _ => c) u₀ b (charSolution (fun _ _ => c) u₀ b) :=
  isSolution_charSolution fun _ _ _ _ _ => intervalIntegrable_const

/-- With a constant balance term `c`, the solution is `u₀(a - t) + c t` below the diagonal and
`b(t - a) + c a` above it. -/
example (T c : ℝ) (u₀ b : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (hu : IsSolution T (fun _ _ => c) u₀ b u)
    (t a : ℝ) (ht : 0 ≤ t) (hT : t ≤ T) (ha : 0 ≤ a) :
    u t a = if t ≤ a then u₀ (a - t) + c * t else b (t - a) + c * a := by
  rw [hu.eq_charSolution ht hT ha]
  simp [charSolution, charIntegral, mul_comm]

/-- Pure transport (`f = 0`) of the initial profile `1` with no inflow: a solution is `1` on and
below the diagonal `a = t` and `0` above it. -/
example (T : ℝ) (u : ℝ → ℝ → ℝ) (hu : IsSolution T (fun _ _ => 0) (fun _ => 1) (fun _ => 0) u)
    (t a : ℝ) (ht : 0 ≤ t) (hT : t ≤ T) (ha : 0 ≤ a) :
    u t a = if t ≤ a then 1 else 0 := by
  rw [hu.eq_charSolution ht hT ha]
  simp [charSolution, charIntegral]

/-- No compatibility condition at the corner: the initial profile `1` and the inflow `0` disagree
at `(0, 0)`, and the transport problem still has a solution, `1` along the diagonal. -/
example (T : ℝ) (t : ℝ) :
    charSolution (fun _ _ => 0) (fun _ => 1) (fun _ => 0) t t = 1 ∧
      IsSolution T (fun _ _ => 0) (fun _ => (1 : ℝ)) (fun _ => 0)
        (charSolution (fun _ _ => 0) (fun _ => 1) (fun _ => 0)) := by
  refine ⟨by simp [charSolution, charIntegral], ?_⟩
  exact isSolution_charSolution fun _ _ _ _ _ => intervalIntegrable_const

/-- Uniqueness: two solutions with the same data agree on `[0, T] × [0, ∞)`, even when the
balance term is not integrable away from the quadrant. -/
example (T : ℝ) (f : ℝ → ℝ → ℝ) (u₀ b : ℝ → ℝ) (u v : ℝ → ℝ → ℝ)
    (hu : IsSolution T f u₀ b u) (hv : IsSolution T f u₀ b v) (t a : ℝ) (ht : 0 ≤ t)
    (hT : t ≤ T) (ha : 0 ≤ a) : u t a = v t a :=
  hu.eq_of_isSolution hv ht hT ha

/-- The characteristic identity relates the values at two points of one characteristic: for the
constant balance term `1`, `u(t, a) - u(t - h, a - h) = h`. -/
example (T : ℝ) (u₀ b : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (hu : IsSolution T (fun _ _ => 1) u₀ b u)
    (t a h : ℝ) (ht : 0 ≤ t) (hT : t ≤ T) (ha : 0 ≤ a) (hh : 0 ≤ h) (hht : h ≤ min t a) :
    u t a - u (t - h) (a - h) = h := by
  rw [hu.characteristic t a h ht hT ha hh hht]
  simp [charIntegral]

end DomainsTest.Biology.Epidemiology.McKendrickVonFoerster
