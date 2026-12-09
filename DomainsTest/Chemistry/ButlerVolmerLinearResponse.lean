/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.ButlerVolmerLinearResponse

/-!
# Butler–Volmer linear-response tests

Concrete positive parameters test the derivative, reciprocal slope, positive resistance,
and two-sided remainder for unequal noncomplementary coefficients and for complementary
coefficients. The complementary instance also tests the simplified resistance formula.

## References

M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare,
Spring 2014, Lecture 13, §3A (linearized Butler–Volmer current and activation resistance).
[Lecture notes](https://old.ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/lecture-notes/MIT10_626S14_S11lec13.pdf),
[course](https://ocw.mit.edu/courses/10-626-electrochemical-energy-systems-spring-2014/).
-/

@[expose] public section

namespace DomainsTest.Chemistry.ButlerVolmerLinearResponse

open Asymptotics Filter Topology Domains.Chemistry.Kinetics.ButlerVolmer

private theorem noncomplementary_response :
    deriv (netCurrentDensity 3 (1 / 2) (1 / 4) 2 4) 0 = 18 ∧
    (18 : ℝ) = 1 / (1 / 18) ∧
    (0 : ℝ) < 1 / 18 ∧
    ((fun η : ℝ => netCurrentDensity 3 (1 / 2) (1 / 4) 2 4 η - η / (1 / 18))
      =O[𝓝 0] (fun η : ℝ => η ^ 2)) := by
  have h := Domains.Chemistry.butlerVolmer_linear_response
    (j₀ := 3) (αₐ := 1 / 2) (α_c := 1 / 4) (F := 8) (R := 1) (T := 2) (n := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert h.1 using 1 <;> norm_num
  · convert h.2.1 using 1
    all_goals norm_num
  · convert h.2.2.1 using 1
    norm_num
  · convert h.2.2.2.1 using 1
    norm_num

private theorem complementary_response :
    deriv (netCurrentDensity 3 (1 / 2) (1 / 2) 2 4) 0 = 24 ∧
    (24 : ℝ) = 1 / (1 / 24) ∧
    (0 : ℝ) < 1 / 24 ∧
    ((fun η : ℝ => netCurrentDensity 3 (1 / 2) (1 / 2) 2 4 η - η / (1 / 24))
      =O[𝓝 0] (fun η : ℝ => η ^ 2)) ∧
    (2 : ℝ) / (2 * 8 * 3 * (1 / 2 + 1 / 2)) = 2 / (2 * 8 * 3) := by
  have h := Domains.Chemistry.butlerVolmer_linear_response
    (j₀ := 3) (αₐ := 1 / 2) (α_c := 1 / 2) (F := 8) (R := 1) (T := 2) (n := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert h.1 using 1 <;> norm_num
  · convert h.2.1 using 1
    all_goals norm_num
  · convert h.2.2.1 using 1
    norm_num
  · convert h.2.2.2.1 using 1
    norm_num
  · simpa only [Nat.cast_ofNat, one_mul] using h.2.2.2.2 (by norm_num)

end DomainsTest.Chemistry.ButlerVolmerLinearResponse
