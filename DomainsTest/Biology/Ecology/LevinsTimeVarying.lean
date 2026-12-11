/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.LevinsTimeVarying
public import Domains.Biology.Ecology.LevinsMetapopulation
import Mathlib.Tactic.NormNum

/-! # Tests for the Levins model with time-varying colonization and extinction

* For constant rates the dichotomy spectrum is the point $e - c$.
* The explicit solutions `levins c e p₀` of the Levins model with constant rates
  (`Domains.Biology.Ecology.LevinsMetapopulation`) satisfy the hypotheses of the three cases:
  with $c = 2$, $e = 1$ colonization dominates and the solution from $1/2$ is asymptotically
  equivalent to $1 / \int_0^t \Phi(t, s) c(s)\,ds$; with $c = 1$, $e = 2$ it decays exponentially;
  with $c = e = 1$ its lower limit is $0$.
-/

public section

namespace DomainsTest.Biology.Ecology.LevinsTimeVarying

open Domains.Biology.Ecology.LevinsTimeVarying Filter Asymptotics
open MathlibExt.Biology.Ecology.LevinsMetapopulation

-- For constant rates the spectrum is the point `e - c`.
example : dichotomySpectrum (fun _ => (1 : ℝ) - 2) = {-1} := by
  rw [(dichotomySpectrum_const _).2.2]
  norm_num

/-- With $c = 2$ and $e = 1$ colonization dominates: the explicit solution from $p(0) = 1/2$ is
asymptotically equivalent to $1 / \int_0^t \Phi(t, s) c(s)\,ds$. -/
theorem levins_two_one_isEquivalent : levins 2 1 (1 / 2) ~[atTop] fun t => 1 / ∫ s in (0 : ℝ)..t,
    Real.exp (∫ r in s..t, ((fun _ => (1 : ℝ)) r - (fun _ => (2 : ℝ)) r)) *
      (fun _ => (2 : ℝ)) s := by
  have h := solution_formula_and_trichotomy (c := fun _ => (2 : ℝ)) (e := fun _ => (1 : ℝ))
    (B := 2) (cs := 2) continuous_const continuous_const two_pos (fun _ => le_rfl)
    (fun _ => le_rfl) (fun _ => by norm_num)
    (isSolution_levins (c := 2) (e := 1) (p₀ := 1 / 2) two_pos.le (by norm_num)).hasDerivAt
    (by simp [levins_zero])
  refine (h.2.1 ?_).2.1
  have : upperBohl (fun t => (fun _ => (1 : ℝ)) t - (fun _ => (2 : ℝ)) t) = 1 - 2 :=
    (dichotomySpectrum_const _).2.1
  rw [this]
  norm_num

/-- With $c = 1$ and $e = 2$ extinction dominates: the explicit solution from $p(0) = 1/2$ decays
exponentially. -/
theorem levins_one_two_decay :
    ∃ L ≥ 1, ∃ η > 0, ∀ t, 0 ≤ t → levins 1 2 (1 / 2) t ≤ L * Real.exp (-(η * t)) := by
  have h := solution_formula_and_trichotomy (c := fun _ => (1 : ℝ)) (e := fun _ => (2 : ℝ))
    (B := 2) (cs := 1) continuous_const continuous_const one_pos (fun _ => le_rfl)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (isSolution_levins (c := 1) (e := 2) (p₀ := 1 / 2) zero_le_one (by norm_num)).hasDerivAt
    (by simp [levins_zero])
  refine h.2.2.1 ?_
  have : lowerBohl (fun t => (fun _ => (2 : ℝ)) t - (fun _ => (1 : ℝ)) t) = 2 - 1 :=
    (dichotomySpectrum_const _).1
  rw [this]
  norm_num

/-- With $c = e = 1$ neither force dominates: the explicit solution from $p(0) = 1/2$ has lower
limit $0$. -/
theorem levins_one_one_liminf : liminf (levins 1 1 (1 / 2)) atTop = 0 := by
  have h := solution_formula_and_trichotomy (c := fun _ => (1 : ℝ)) (e := fun _ => (1 : ℝ))
    (B := 1) (cs := 1) continuous_const continuous_const one_pos (fun _ => le_rfl)
    (fun _ => le_rfl) (fun _ => by norm_num)
    (isSolution_levins (c := 1) (e := 1) (p₀ := 1 / 2) zero_le_one (by norm_num)).hasDerivAt
    (by simp [levins_zero])
  refine h.2.2.2 ?_
  have h1 : lowerBohl (fun t => (fun _ => (1 : ℝ)) t - (fun _ => (1 : ℝ)) t) = 1 - 1 :=
    (dichotomySpectrum_const _).1
  have h2 : upperBohl (fun t => (fun _ => (1 : ℝ)) t - (fun _ => (1 : ℝ)) t) = 1 - 1 :=
    (dichotomySpectrum_const _).2.1
  rw [h1, h2]
  norm_num

end DomainsTest.Biology.Ecology.LevinsTimeVarying
