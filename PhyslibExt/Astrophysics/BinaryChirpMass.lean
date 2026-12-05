/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chirp mass of a binary

## i. Mass conventions

Both component masses are positive and measured in the same units. Write `M = x + y`,
`μ = x * y / M` and `η = μ / M`. The chirp mass is `η^(3/5) M`. In the leading Newtonian
quadrupole formula for a circular inspiral it is the only mass parameter in the frequency
sweep. The results below concern the algebra of these masses, not the waveform dynamics.

## ii. Reference

C. Cutler and É. É. Flanagan, “Gravitational waves from merging compact binaries: How accurately
can one extract the binary's parameters from the inspiral waveform?”, *Phys. Rev. D* 49 (1994),
2658–2697, [§II.C, Eqs. (16) and (19)](https://arxiv.org/abs/gr-qc/9402014v1).
The paper uses `G = c = 1`; its detector-frame mass parameters include the cosmological redshift.
-/

@[expose] public section

namespace Astrophysics.Binary

/-- Chirp mass of component masses `x` and `y`: `η^(3/5) · M`, where `M = x + y` is the total
mass and `η = x y / M²` the symmetric mass ratio. The mass formulas and their physical
interpretation below apply to positive component masses. -/
noncomputable def chirpMass (x y : ℝ) : ℝ :=
  (x * y / (x + y) ^ 2) ^ (3 / 5 : ℝ) * (x + y)

/-- The symmetric mass ratio equals reduced mass divided by total mass. -/
lemma symmetricRatio_eq_reduced_div_total (x y : ℝ) :
    x * y / (x + y) ^ 2 = (x * y / (x + y)) / (x + y) := by
  rw [div_div, pow_two]

/-- Exchanging the two bodies does not change the chirp mass. -/
lemma chirpMass_comm (x y : ℝ) : chirpMass x y = chirpMass y x := by
  simp only [chirpMass, mul_comm x y, add_comm x y]

/-- For `x, y > 0`, the chirp mass is `(x y)^(3/5) / (x + y)^(1/5)`. -/
lemma chirpMass_eq_component {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    chirpMass x y = (x * y) ^ (3 / 5 : ℝ) / (x + y) ^ (1 / 5 : ℝ) := by
  have h := add_pos hx hy
  have hpow : ((x + y) ^ 2) ^ (3 / 5 : ℝ) = (x + y) ^ (1 / 5 : ℝ) * (x + y) := by
    rw [← Real.rpow_natCast_mul h.le, ← Real.rpow_add_one h.ne']
    norm_num
  rw [chirpMass, Real.div_rpow (mul_pos hx hy).le (sq_nonneg _) _, hpow]
  field_simp

/-- For `x, y > 0`, the chirp mass is `μ^(3/5) · M^(2/5)`, where `μ = x y / (x + y)` is the
reduced mass and `M = x + y` the total mass. -/
lemma chirpMass_eq_reduced {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    chirpMass x y = (x * y / (x + y)) ^ (3 / 5 : ℝ) * (x + y) ^ (2 / 5 : ℝ) := by
  have h := add_pos hx hy
  have hμ := div_pos (mul_pos hx hy) h
  rw [chirpMass, symmetricRatio_eq_reduced_div_total, Real.div_rpow hμ.le h.le _]
  have hsum : (x + y) ^ (3 / 5 : ℝ) * (x + y) ^ (2 / 5 : ℝ) = x + y := by
    rw [← Real.rpow_add h]; norm_num
  have hp := Real.rpow_pos_of_pos h (3 / 5 : ℝ)
  calc
    _ = ((x * y / (x + y)) ^ (3 / 5 : ℝ) / (x + y) ^ (3 / 5 : ℝ)) *
        ((x + y) ^ (3 / 5 : ℝ) * (x + y) ^ (2 / 5 : ℝ)) := congrArg _ hsum.symm
    _ = _ := by field_simp [hp.ne']

/-- For `x, y > 0` and `k > 0`, multiplying both component masses by `k` multiplies the chirp
mass by `k`: `chirpMass (k x) (k y) = k · chirpMass x y`. -/
lemma chirpMass_scale {x y k : ℝ} (hx : 0 < x) (hy : 0 < y) (hk : 0 < k) :
    chirpMass (k * x) (k * y) = k * chirpMass x y := by
  have h := add_pos hx hy
  have he : (k * x) * (k * y) / (k * (x + y)) ^ 2 = x * y / (x + y) ^ 2 := by
    field_simp
  simp only [chirpMass, ← mul_add, he]
  ring

/-- For `x, y > 0` and redshift `z > -1`, the detector-frame chirp mass, computed from the
masses `(1 + z) x` and `(1 + z) y`, is `(1 + z)` times the source-frame chirp mass. -/
lemma chirpMass_redshift {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : -1 < z) :
    chirpMass ((1 + z) * x) ((1 + z) * y) = (1 + z) * chirpMass x y :=
  chirpMass_scale hx hy (by linarith)

/-- For `x, y > 0`, the symmetric mass ratio `x y / (x + y)²` satisfies `0 < x y / (x + y)²`
and `x y / (x + y)² ≤ 1/4`, with equality exactly when `x = y`. -/
lemma symmetricRatio_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < x * y / (x + y) ^ 2 ∧ x * y / (x + y) ^ 2 ≤ 1 / 4 ∧
      (x * y / (x + y) ^ 2 = 1 / 4 ↔ x = y) := by
  have h := sq_pos_of_pos (add_pos hx hy)
  refine ⟨div_pos (mul_pos hx hy) h, (div_le_iff₀ h).2 (by nlinarith [sq_nonneg (x-y)]), ?_⟩
  rw [div_eq_iff h.ne']
  constructor
  · intro he
    nlinarith [sq_nonneg (x-y), sq_nonneg (x+y)]
  · rintro rfl
    ring

/-- For `x, y > 0` and total mass `M = x + y`, the chirp mass is at most `4^(-3/5) · M`, with
equality exactly when `x = y`. -/
lemma chirpMass_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    chirpMass x y ≤ (4 : ℝ) ^ (-(3 / 5 : ℝ)) * (x + y) ∧
      (chirpMass x y = (4 : ℝ) ^ (-(3 / 5 : ℝ)) * (x + y) ↔ x = y) := by
  obtain ⟨he, hb, hi⟩ := symmetricRatio_bounds hx hy
  have h := add_pos hx hy
  rw [Real.rpow_neg_eq_inv_rpow, ← one_div]
  constructor
  · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow he.le hb (by norm_num)) h.le
  · rw [chirpMass, mul_left_inj' h.ne', Real.rpow_left_inj he.le (by norm_num) (by norm_num)]
    exact hi

/-- For `x, y > 0`, the mass combination in the leading quadrupole luminosity is a chirp-mass
power: `chirpMass x y ^ (10/3) = μ² · M^(4/3)`, where `μ = x y / (x + y)` is the reduced mass and
`M = x + y` the total mass. -/
lemma chirpMass_rpow_ten_thirds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    chirpMass x y ^ (10 / 3 : ℝ) = (x * y / (x + y)) ^ 2 * (x + y) ^ (4 / 3 : ℝ) := by
  have h := add_pos hx hy
  have hu := div_pos (mul_pos hx hy) h
  rw [chirpMass_eq_reduced hx hy, Real.mul_rpow (Real.rpow_nonneg hu.le _)
    (Real.rpow_nonneg h.le _), ← Real.rpow_mul hu.le, ← Real.rpow_mul h.le]
  norm_num

private lemma sqrt_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ x) :
    Real.sqrt (1 - 4 * (x * y / (x + y) ^ 2)) = (x - y) / (x + y) := by
  have h := add_pos hx hy
  have he : 1 - 4 * (x * y / (x + y) ^ 2) = ((x - y) / (x + y)) ^ 2 := by
    field_simp
    ring
  rw [he, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hyx) h.le)]

/-- For `x ≥ y > 0`, with symmetric mass ratio `η = x y / (x + y)²` and chirp mass `𝓜`, the
total mass is `M = η^(-3/5) · 𝓜 = x + y`, the heavier component is `x = M (1 + √(1 - 4η)) / 2`
and the lighter is `y = M (1 - √(1 - 4η)) / 2`. The two agree for an equal-mass pair. -/
theorem chirpMass_recover {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ x) :
    let η := x * y / (x + y) ^ 2
    let M := η ^ (-(3 / 5 : ℝ)) * chirpMass x y
    M = x + y ∧ M * (1 + Real.sqrt (1 - 4 * η)) / 2 = x ∧
      M * (1 - Real.sqrt (1 - 4 * η)) / 2 = y := by
  dsimp only
  have he := (symmetricRatio_bounds hx hy).1
  have h := add_pos hx hy
  have ht : (x * y / (x + y) ^ 2) ^ (-(3 / 5 : ℝ)) * chirpMass x y = x + y := by
    rw [chirpMass, Real.rpow_neg he.le, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos he _).ne']
  rw [ht, sqrt_gap hx hy hyx]
  refine ⟨rfl, ?_, ?_⟩ <;> field_simp <;> ring

/-- Conversely, for every chirp mass `c > 0` and every symmetric mass ratio `η` with
`0 < η ≤ 1/4`, there are component masses `x ≥ y > 0`, the heavier first, with
`x y / (x + y)² = η` and chirp mass `c`. -/
theorem exists_components_of_chirpMass {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hη' : η ≤ 1 / 4) :
    ∃ x y : ℝ, 0 < y ∧ y ≤ x ∧ x * y / (x + y) ^ 2 = η ∧ chirpMass x y = c := by
  let M := η ^ (-(3 / 5 : ℝ)) * c
  let d := Real.sqrt (1 - 4 * η)
  have hM : 0 < M := mul_pos (Real.rpow_pos_of_pos hη _) hc
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = 1 - 4 * η := Real.sq_sqrt (by linarith)
  have hd1 : d < 1 := by nlinarith
  let x := M * (1 + d) / 2
  let y := M * (1 - d) / 2
  have hs : x + y = M := by dsimp only [x, y]; ring
  have hr : x * y / (x + y) ^ 2 = η := by
    rw [hs, div_eq_iff (pow_ne_zero _ hM.ne')]
    dsimp only [x, y]
    linear_combination -(M ^ 2 / 4) * hd2
  refine ⟨x, y, div_pos (mul_pos hM (sub_pos.mpr hd1)) (by norm_num), ?_, hr, ?_⟩
  · dsimp only [x, y]; nlinarith [mul_nonneg hM.le hd]
  · rw [chirpMass, hr, hs]
    dsimp only [M]
    rw [Real.rpow_neg hη.le, mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hη _).ne']

/-- A chirp mass alone does not identify the pair, even with the heavier body first: for every
`c > 0` there are `a > 0` and `x > y > 0` with `chirpMass a a = c` and `chirpMass x y = c`. -/
theorem chirpMass_not_identifying {c : ℝ} (hc : 0 < c) :
    ∃ a x y : ℝ, 0 < a ∧ 0 < y ∧ y < x ∧ chirpMass a a = c ∧ chirpMass x y = c := by
  obtain ⟨a, b, hb, hba, hratio, hchirp⟩ :=
    exists_components_of_chirpMass (η := 1 / 4) hc (by norm_num) le_rfl
  have ha := hb.trans_le hba
  have hab := (symmetricRatio_bounds ha hb).2.2.mp hratio
  subst b
  obtain ⟨x, y, hy, hyx, he, hxy⟩ :=
    exists_components_of_chirpMass (η := 1 / 8) hc (by norm_num) (by norm_num)
  have hne : x ≠ y := by
    intro h
    have := (symmetricRatio_bounds (hy.trans_le hyx) hy).2.2.mpr h
    linarith
  exact ⟨a, x, y, ha, hy, lt_of_le_of_ne hyx hne.symm, hchirp, hxy⟩

end Astrophysics.Binary
