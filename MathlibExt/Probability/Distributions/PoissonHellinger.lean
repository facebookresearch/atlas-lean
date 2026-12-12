/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential tilting of the Hellinger integral of two Poisson laws

The exponential generating series also works at rate zero, where the law is a point mass.
-/

@[expose] public section

namespace ProbabilityTheory

open Real
open scoped NNReal

/-- **Exponentially tilted Poisson Hellinger integral.**
For nonnegative rates `r,u`, order `0 < t < 1`, and real `s,d`, the sum of the products of
Poisson masses to powers `t,1-t`, weighted by `exp (s k + d)`, is
`exp (r^t u^(1-t) exp s - t r - (1-t) u + d)`. In particular `s=d=0` gives the affinity
of order `t`, including when a rate vanishes.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, equations (7)–(9) and (22);
the tilt for arbitrary real `s,d` and the extension to either rate zero are derived here. -/
theorem hasSum_poissonMeasure_hellinger_exp (r u : ℝ≥0) (t : Set.Ioo (0 : ℝ) 1) (s d : ℝ) :
    HasSum (fun k : ℕ => (poissonMeasure r).real {k} ^ (t : ℝ) *
      (poissonMeasure u).real {k} ^ (1 - (t : ℝ)) * exp (s * k + d))
      (exp ((r : ℝ) ^ (t : ℝ) * (u : ℝ) ^ (1 - (t : ℝ)) * exp s -
        (t : ℝ) * r - (1 - (t : ℝ)) * u + d)) := by
  let z := (r : ℝ) ^ (t : ℝ) * (u : ℝ) ^ (1 - (t : ℝ)) * exp s
  let b := -(r : ℝ) * (t : ℝ) + -(u : ℝ) * (1 - (t : ℝ)) + d
  have hz : HasSum (fun k : ℕ => z ^ k / (k.factorial : ℝ)) (exp z) := by
    simpa only [exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp z
  have hlast : exp b * exp z = exp (z - (t : ℝ) * r - (1 - (t : ℝ)) * u + d) := by
    rw [← exp_add]
    congr 1
    dsimp [b]
    ring
  rw [← hlast]
  refine (hz.mul_left (exp b)).congr_fun fun k => ?_
  have mass (v : ℝ≥0) (w : ℝ) : (poissonMeasure v).real {k} ^ w =
      exp (-(v : ℝ) * w) * ((v : ℝ) ^ w) ^ k / (k.factorial : ℝ) ^ w := by
    rw [poissonMeasure_real_singleton, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← exp_mul,
      ← Real.rpow_natCast_mul v.coe_nonneg, mul_comm (k : ℝ) w, Real.rpow_mul_natCast v.coe_nonneg]
  rw [mass, mass, div_mul_div_comm, ← Real.rpow_add (by positivity : 0 < (k.factorial : ℝ)),
    show (t : ℝ) + (1 - (t : ℝ)) = 1 by ring, Real.rpow_one, exp_add (s * k) d,
    exp_mul s (k : ℝ), Real.rpow_natCast]
  simp only [b, z, exp_add, mul_pow]
  ring

end ProbabilityTheory
