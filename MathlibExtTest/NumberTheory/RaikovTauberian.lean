/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RaikovTauberian

/-!
# The simple-pole case of Raikov's theorem

A simple pole with residue one gives a limiting arithmetic mean of one.
-/

open Filter Asymptotics Topology

example {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hconv : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (a n : ℂ)) s)
    {H : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hUre : {s : ℂ | 1 ≤ s.re} ⊆ U)
    (hH : DifferentiableOn ℂ H U) (hH0 : ∀ s : ℂ, 1 ≤ s.re → H s ≠ 0)
    (h1 : H 1 = 1) (hF : ∀ s : ℂ, 1 < s.re →
      LSeries (fun n => (a n : ℂ)) s = H s / (s - 1)) :
    Tendsto (fun x : ℕ => (∑ n ∈ Finset.Icc 1 x, (a n : ℂ)) / x) atTop (𝓝 1) := by
  have h := MetaMathlibExt.isEquivalent_sum_of_LSeries_eq_div_cpow ha (α := 0) zero_lt_one
    hconv hU hUre hH hH0 (by simpa using hF)
  have h' : IsEquivalent atTop (fun x : ℕ => ∑ n ∈ Finset.Icc 1 x, (a n : ℂ))
      (fun x : ℕ => (x : ℂ)) := by simpa [h1] using h
  apply (isEquivalent_iff_tendsto_one _).mp h'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact_mod_cast hn.ne'
