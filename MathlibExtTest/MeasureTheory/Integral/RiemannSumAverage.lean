/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.RiemannSumAverage

open MeasureTheory Filter Topology

-- One function, with no exceptional points (`ε = 0`): lower bounds on the Riemann sums bound
-- the integral.
example {d : ℕ} (f : UnitAddTorus (Fin d) → ℝ) (hf : Continuous f) (a : ℝ)
    (h : ∀ N : ℕ, a ≤ ((N : ℝ) ^ d)⁻¹ *
      ∑ i : Fin d → Fin N, f (fun k => (((i k : ℕ) / N : ℝ) : UnitAddCircle))) :
    a ≤ ∫ u, f u := by
  have := UnitAddTorus.le_average_integral_of_riemannSum_lower_bound (ι := Unit)
    (fun _ => f) (fun _ => hf) a 0 (fun _ => 0) tendsto_const_nhds
    (Eventually.of_forall fun N => by simpa using h N)
  simpa using this

-- The exceptional proportion `ε_N = 1 / N` tends to `0`.
example {d : ℕ} {ι : Type*} [Fintype ι] (f : ι → UnitAddTorus (Fin d) → ℝ)
    (hf : ∀ l, Continuous (f l)) (a X : ℝ)
    (h : ∀ N : ℕ, a * (1 - 1 / (N : ℝ)) - X * (1 / (N : ℝ)) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ l, ((N : ℝ) ^ d)⁻¹ *
        ∑ i : Fin d → Fin N, f l (fun k => (((i k : ℕ) / N : ℝ) : UnitAddCircle))) :
    a ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ l, ∫ u, f l u :=
  UnitAddTorus.le_average_integral_of_riemannSum_lower_bound f hf a X (fun N => 1 / (N : ℝ))
    tendsto_one_div_atTop_nhds_zero_nat (Eventually.of_forall h)

#print axioms UnitAddTorus.le_average_integral_of_riemannSum_lower_bound
