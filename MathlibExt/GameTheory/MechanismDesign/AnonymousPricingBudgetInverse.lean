/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

/-! # The inverse of the potential budget `R` on positive budgets

`R(p) = p log(p² / (p² - 1))` is the right-hand side of constraint (C2) of Program (P1) in Jin, Lu,
Qi, Tang and Xiao, *Tight approximation ratio of anonymous pricing*, arXiv:1811.00763. On `(1, ∞)`
it is positive, strictly decreasing, tends to `∞` at `1⁺` and to `0` at `∞` (Lemma 3 there;
`R_pos`, `strictAntiOn_R`, `tendsto_R_one`, `tendsto_R_atTop`). Their Algorithm 1 sets
`u* = R⁻¹(ε)` and `γ* = R⁻¹(δ*)` for positive `ε` and `δ*`, and their Algorithm 2 defines a new
`γ` by adding a step `Δ` to `R(γ)`. This file supplies that inverse on positive budgets:

* `exists_R_eq`: every budget `c > 0` is a value `R(p)` at some price `p > 1`;
* `Rinv`: for a budget `c > 0`, the unique price `p > 1` with `R(p) = c` (`one_lt_Rinv`, `R_Rinv`,
  `Rinv_R`); it is strictly decreasing on positive budgets (`Rinv_lt_Rinv`).

`Rinv` is a total function. At a budget `c ≤ 0` no price `p > 1` has `R(p) = c`, and the value of
`Rinv c` there is unspecified and has no meaning as a price.
-/

@[expose] public section

open Real Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

/-- **Every positive budget is attained.** Every budget `c > 0` is a value `R(p)` at some price
`p > 1`. -/
theorem exists_R_eq {c : ℝ} (hc : 0 < c) : ∃ p ∈ Ioi (1 : ℝ), R p = c := by
  obtain ⟨a, ha1, hac⟩ :=
    ((tendsto_R_one.eventually (eventually_gt_atTop c)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hbc, hb⟩ := ((tendsto_R_atTop.eventually (gt_mem_nhds hc)).and
    (eventually_gt_atTop a)).exists
  have ha : (1 : ℝ) < a := hac
  have hcont : ContinuousOn R (Icc a b) := continuousOn_R.mono fun x hx => ha.trans_le hx.1
  obtain ⟨p, hp, hpc⟩ := intermediate_value_Icc' hb.le hcont ⟨hbc.le, ha1.le⟩
  exact ⟨p, ha.trans_le hp.1, hpc⟩

/-- **Inverse of the potential budget.** The inverse `R⁻¹` of `R` on `(1, ∞)`. For a budget
`c > 0` it is the unique price `p > 1` with `R(p) = c` (`one_lt_Rinv`, `R_Rinv`, `Rinv_R`). It is a
total function: for `c ≤ 0` no such price exists, and its value there is unspecified. -/
noncomputable def Rinv (c : ℝ) : ℝ := Function.invFunOn R (Ioi 1) c

/-- **The inverse price exceeds one.** `R⁻¹(c) > 1` for a budget `c > 0`. -/
theorem one_lt_Rinv {c : ℝ} (hc : 0 < c) : 1 < Rinv c :=
  Function.invFunOn_mem (exists_R_eq hc)

/-- **Potential budget of the inverse price.** `R(R⁻¹(c)) = c` for a budget `c > 0`. -/
theorem R_Rinv {c : ℝ} (hc : 0 < c) : R (Rinv c) = c :=
  Function.invFunOn_eq (exists_R_eq hc)

/-- **Inverse of a potential budget value.** `R⁻¹(R(p)) = p` for `p > 1`. -/
theorem Rinv_R {p : ℝ} (hp : 1 < p) : Rinv (R p) = p :=
  strictAntiOn_R.injOn (one_lt_Rinv (R_pos hp)) hp (R_Rinv (R_pos hp))

/-- **The inverse is strictly decreasing.** For budgets `0 < c < d`, `R⁻¹(d) < R⁻¹(c)`: a larger
budget comes from a smaller price. -/
theorem Rinv_lt_Rinv {c d : ℝ} (hc : 0 < c) (hcd : c < d) : Rinv d < Rinv c := by
  have hd : 0 < d := hc.trans hcd
  by_contra h
  push Not at h
  have := strictAntiOn_R.antitoneOn (one_lt_Rinv hc) (one_lt_Rinv hd) h
  rw [R_Rinv hc, R_Rinv hd] at this
  linarith

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
