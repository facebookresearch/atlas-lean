/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ContinuumSingletonDesign
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- At fixed mesh ratio and endpoint padding, the finite design's guaranteed
-- score times the log of its *actual* rate range has the claimed limit.
open Real Filter Topology in
example (q M : ℝ) (hq : 1<q) (hM : 1<M) :
    let G := exp (-(1/M))-exp (-M)
    Tendsto (fun n : ℕ => G/((q-1)*n)*log (q^n/M^2)) atTop (𝓝 (log q/(q-1)*G)) := by
  intro G; have dq := (sub_pos.mpr hq).ne'; have pq := (zero_lt_one.trans hq).ne'
  have pm := (zero_lt_one.trans hM).ne'
  have inv : Tendsto (fun n : ℕ => ((n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have constant : Tendsto (fun _ : ℕ => log q/(q-1)*G) atTop (𝓝 (log q/(q-1)*G)) := tendsto_const_nhds
  have h := constant.sub (inv.const_mul (G*log (M^2)/(q-1)))
  apply Filter.Tendsto.congr' _ (show Tendsto _ _ (𝓝 (log q/(q-1)*G)) from by simpa only [mul_zero,sub_zero] using h)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have pn : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  change log q/(q-1)*G-(G*log (M^2)/(q-1))*(n:ℝ)⁻¹=_
  rw [log_div (pow_ne_zero _ pq) (pow_ne_zero _ pm),log_pow q n]; field_simp
