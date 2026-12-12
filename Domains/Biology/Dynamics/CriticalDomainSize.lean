/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.TuringPatterns
public import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Nat

/-!
# Critical domain size and unstable Neumann mode count

On a one-dimensional domain `[0, L]` (`L > 0`) with homogeneous Neumann boundary conditions,
the non-constant Neumann modes are `cos (n π x / L)` with `n ≥ 1`, of squared wavenumber
`(n π / L)²` (`MathlibExt.Biology.Dynamics.TuringPatterns.neumannWavenumber`). When the
continuous Turing instability band is the open interval `(k₋², k₊²)` with `0 < k₋ < k₊`,
the count of unstable non-constant Neumann modes is the number of `n ≥ 1` with
`k₋² < (n π / L)² < k₊²`. No mode fits when `L ≤ π / k₊`; at least one fits once
`L > π / (k₊ - k₋)`; and the count grows like `(k₊ - k₋) L / π`.

Source: J. D. Murray, *Mathematical Biology II: Spatial Models and Biomedical
Applications*, 3rd ed., Springer (2003), Ch. 2, §§2.4–2.5,
https://doi.org/10.1007/b98869.
-/

@[expose] public section

namespace WantedExt.Biology.CriticalDomainSizeWanted

open MathlibExt.Biology.Dynamics.TuringPatterns

/-- The count `N(L)` of unstable non-constant Neumann modes on `[0, L]`: the number of
`n ≥ 1` whose squared Neumann wavenumber `(n π / L)²` lies in the open instability band
`(k₋², k₊²)`. -/
noncomputable def unstableNeumannModeCount (kminus kplus L : ℝ) : ℕ :=
  {n : ℕ | 1 ≤ n ∧ kminus ^ 2 < (neumannWavenumber L n) ^ 2 ∧
    (neumannWavenumber L n) ^ 2 < kplus ^ 2}.ncard

private theorem mode_set_eq {kminus kplus L : ℝ}
    (hlo : 0 < kminus) (hlt : kminus < kplus) (hL : 0 < L) :
    {n : ℕ | 1 ≤ n ∧ kminus ^ 2 < (neumannWavenumber L n) ^ 2 ∧
      (neumannWavenumber L n) ^ 2 < kplus ^ 2} =
      Set.Ico (⌊kminus * L / Real.pi⌋₊ + 1) ⌈kplus * L / Real.pi⌉₊ := by
  ext n
  have hw : 0 ≤ neumannWavenumber L n := by
    unfold neumannWavenumber
    positivity
  have ha : 0 < kminus * L / Real.pi := by positivity
  have hp : 0 < kplus := hlo.trans hlt
  have hleft : kminus < neumannWavenumber L n ↔ kminus * L / Real.pi < n := by
    unfold neumannWavenumber
    rw [lt_div_iff₀ hL, div_lt_iff₀ Real.pi_pos]
  have hright : neumannWavenumber L n < kplus ↔ (n : ℝ) < kplus * L / Real.pi := by
    unfold neumannWavenumber
    rw [div_lt_iff₀ hL, lt_div_iff₀ Real.pi_pos]
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, Nat.add_one_le_iff,
    Nat.floor_lt ha.le, Nat.lt_ceil, sq_lt_sq₀ hlo.le hw, sq_lt_sq₀ hw hp.le,
    hleft, hright]
  constructor
  · exact fun h => h.2
  · intro h
    have hn : 0 < n := by exact_mod_cast ha.trans h.1
    exact ⟨hn, h⟩

private theorem mode_count_eq {kminus kplus L : ℝ}
    (hlo : 0 < kminus) (hlt : kminus < kplus) (hL : 0 < L) :
    unstableNeumannModeCount kminus kplus L =
      ⌈kplus * L / Real.pi⌉₊ - (⌊kminus * L / Real.pi⌋₊ + 1) := by
  rw [unstableNeumannModeCount, mode_set_eq hlo hlt hL, Set.ncard_Ico_nat]

private theorem mode_count_bounds {kminus kplus : ℝ}
    (hlo : 0 < kminus) (hlt : kminus < kplus) (L : ℝ) (hL : 0 < L) :
    (kplus - kminus) / Real.pi * L - 1 ≤ (unstableNeumannModeCount kminus kplus L : ℝ) ∧
    (unstableNeumannModeCount kminus kplus L : ℝ) ≤ (kplus - kminus) / Real.pi * L + 1 := by
  have ha : 0 ≤ kminus * L / Real.pi := by positivity
  have hb : 0 < kplus * L / Real.pi := by
    exact div_pos (mul_pos (hlo.trans hlt) hL) Real.pi_pos
  have hab : kminus * L / Real.pi < kplus * L / Real.pi :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hL) Real.pi_pos
  have horder : ⌊kminus * L / Real.pi⌋₊ + 1 ≤ ⌈kplus * L / Real.pi⌉₊ :=
    Nat.floor_lt_ceil_of_lt_of_pos hab hb
  rw [mode_count_eq hlo hlt hL, Nat.cast_sub horder, Nat.cast_add, Nat.cast_one]
  have hf := Nat.floor_le ha
  have hf' := Nat.lt_floor_add_one (kminus * L / Real.pi)
  have hc := Nat.le_ceil (kplus * L / Real.pi)
  have hc' := Nat.ceil_lt_add_one hb.le
  have hlength : kplus * L / Real.pi - kminus * L / Real.pi =
      (kplus - kminus) / Real.pi * L := by ring
  constructor <;> linarith

/-- **Murray 1D critical domain size and mode count** (Murray 2003, ch. 2, §§2.4–2.5).
Consider a two-component reaction–diffusion system on `[0, L]` (`L > 0`) with homogeneous
Neumann boundary conditions, linearized spatial eigenvalues `(n π / L)²` (`n ≥ 1`, via
`neumannWavenumber`), and continuous Turing instability band the open interval `(k₋², k₊²)`
with `0 < k₋ < k₊`. Let `N(L) = unstableNeumannModeCount k₋ k₊ L` be the count of unstable
non-constant Neumann modes. Then:

1. *Minimum domain length:* for every `L ∈ (0, π / k₊]`, `N(L) = 0`.
2. *Exact mode-count bounds:* for every `L > 0`,
   `(k₊ - k₋) / π * L - 1 ≤ N(L) ≤ (k₊ - k₋) / π * L + 1`.
3. *Guaranteed patterning and asymptotic growth:* whenever `L > π / (k₊ - k₋)`, `N(L) ≥ 1`;
   moreover `N(L) / L → (k₊ - k₋) / π` as `L → ∞`.

Source: J. D. Murray, *Mathematical Biology II: Spatial Models and Biomedical
Applications*, 3rd ed., Springer (2003), Ch. 2, §§2.4–2.5,
https://doi.org/10.1007/b98869. -/
public theorem critical_domain_size_neumann_mode_count {kminus kplus : ℝ}
    (hlo : 0 < kminus) (hlt : kminus < kplus) :
    (∀ L : ℝ, 0 < L → L ≤ Real.pi / kplus →
      unstableNeumannModeCount kminus kplus L = 0) ∧
    (∀ L : ℝ, 0 < L →
      (kplus - kminus) / Real.pi * L - 1 ≤ (unstableNeumannModeCount kminus kplus L : ℝ) ∧
      (unstableNeumannModeCount kminus kplus L : ℝ) ≤ (kplus - kminus) / Real.pi * L + 1) ∧
    (∀ L : ℝ, Real.pi / (kplus - kminus) < L →
      1 ≤ unstableNeumannModeCount kminus kplus L) ∧
    Filter.Tendsto (fun L : ℝ => (unstableNeumannModeCount kminus kplus L : ℝ) / L)
      Filter.atTop (nhds ((kplus - kminus) / Real.pi))
    := by
  have hp : 0 < kplus := hlo.trans hlt
  have hgap : 0 < kplus - kminus := sub_pos.mpr hlt
  refine ⟨?_, mode_count_bounds hlo hlt, ?_, ?_⟩
  · intro L hL hsmall
    rw [mode_count_eq hlo hlt hL]
    apply Nat.sub_eq_zero_of_le
    have hb : kplus * L / Real.pi ≤ 1 := by
      rw [div_le_iff₀ Real.pi_pos]
      have h := (le_div_iff₀ hp).mp hsmall
      linarith
    have hc : ⌈kplus * L / Real.pi⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hb)
    exact hc.trans (Nat.succ_le_succ (Nat.zero_le _))
  · intro L hlarge
    have hL : 0 < L := (div_pos Real.pi_pos hgap).trans hlarge
    have hwidth : 1 < (kplus - kminus) / Real.pi * L := by
      have h := (div_lt_iff₀ hgap).mp hlarge
      rw [div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos]
      linarith
    have hn : 0 < (unstableNeumannModeCount kminus kplus L : ℝ) := by
      linarith [(mode_count_bounds hlo hlt L hL).1]
    exact_mod_cast hn
  · have hminus : Filter.Tendsto (fun L : ℝ => (kplus - kminus) / Real.pi - L⁻¹)
        Filter.atTop (nhds ((kplus - kminus) / Real.pi)) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have hplus : Filter.Tendsto (fun L : ℝ => (kplus - kminus) / Real.pi + L⁻¹)
        Filter.atTop (nhds ((kplus - kminus) / Real.pi)) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero (𝕜 := ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hminus hplus
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
      rw [le_div_iff₀ hL]
      simpa [sub_mul, inv_mul_cancel₀ hL.ne'] using (mode_count_bounds hlo hlt L hL).1
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
      rw [div_le_iff₀ hL]
      simpa [add_mul, inv_mul_cancel₀ hL.ne'] using (mode_count_bounds hlo hlt L hL).2

end WantedExt.Biology.CriticalDomainSizeWanted
