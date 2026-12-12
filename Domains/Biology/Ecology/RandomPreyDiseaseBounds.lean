/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.RandomPreyDiseaseModel
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import MathlibExt.Analysis.ODE.ComparisonBounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pathwise comparison and extinction for the prey-disease model

Source: de Jesus, Silva and Vilarinho, <https://arxiv.org/abs/2007.10188v1>,
Propositions 2, 4, 5, 8 and 9.
-/

@[expose] public section

open Set Filter Topology

namespace Domains.Biology.Ecology.RandomPreyDisease

/-- On a fixed upper mass band, the lower weighted mass satisfies the lower
linear differential inequality, before clamping its equilibrium at zero.

Derived here by dropping nonnegative transfer terms and bounding predator competition.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Eq. (14). -/
theorem lower_mass_drift (p : Rates) (R : Responses) (q : RecruitmentRange) (load U : ℝ)
    (hLoad : lower q ≤ load) (x : State) (hx : x ∈ viable)
    (hU : mass p (max p.gamma p.r) x ≤ U) :
    min p.gamma p.r * lower q - p.delta2 * U ^ 2 -
      max p.c p.delta1 * mass p (min p.gamma p.r) x ≤
      mass p (min p.gamma p.r) (field p R.f R.g load x) := by
  have hs := hx.1
  have hi := hx.2.1
  have hz := hx.2.2
  let a := min p.gamma p.r
  let k := max p.c p.delta1
  have ha : 0 ≤ a := le_min p.gamma_pos.le p.r_pos.le
  have hr := mul_le_mul_of_nonneg_left hLoad ha
  have hS := mul_le_mul_of_nonneg_right (p.mu_lt_c.le.trans (le_max_left p.c p.delta1))
    (mul_nonneg ha hs)
  have hI := mul_le_mul_of_nonneg_right (le_max_left p.c p.delta1) (mul_nonneg p.r_pos.le hi)
  have hP := mul_le_mul_of_nonneg_right (le_max_right p.c p.delta1) hz
  have hf : 0 ≤ (p.gamma - a) * R.f x * x.2.2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (R.f_nonneg x hx)) hz
  have hb : 0 ≤ p.beta * (p.r - a) * x.1 * x.2.1 :=
    mul_nonneg (mul_nonneg (mul_nonneg p.beta_pos.le (sub_nonneg.mpr (min_le_right _ _))) hs) hi
  have hzU : x.2.2 ≤ U := by
    unfold mass at hU
    linarith [mul_nonneg (p.gamma_pos.le.trans (le_max_left p.gamma p.r)) hs,
      mul_nonneg p.r_pos.le hi]
  have hquad : x.2.2 ^ 2 ≤ U ^ 2 := by
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hzU), sq_nonneg (U - x.2.2)]
  have hd := mul_le_mul_of_nonneg_left hquad p.delta2_pos.le
  rw [mass_field]
  change a * lower q - p.delta2 * U ^ 2 - k * mass p a x ≤ _
  unfold mass
  nlinarith

/-- A susceptible predation response is bounded by its value at the upper
susceptible level, with the other populations set to zero.

Derived here by applying all three monotonicities on the orthant.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, (H2) and Eq. (27). -/
theorem response_le_at_cap (R : Responses) {x : State} (hx : x ∈ viable)
    {L : ℝ} (hL : x.1 ≤ L) : R.f x ≤ R.f (L, 0, 0) := by
  rcases x with ⟨s, i, z⟩
  have hs := hx.1
  have hi := hx.2.1
  have hz := hx.2.2
  calc
    R.f (s, i, z) ≤ R.f (s, i, 0) := R.f_p ⟨hs, hi, le_rfl⟩ hz
    _ ≤ R.f (s, 0, 0) := R.f_i ⟨hs, le_rfl, le_rfl⟩ hi
    _ ≤ R.f (L, 0, 0) := R.f_s ⟨hs, le_rfl, le_rfl⟩ hL

/-- The lower susceptible comparison has intercept `ξ` and slope `−ζ` at a
weighted-population cap `U` (use `U = Θᵘ + δ` for the theorem).

Derived here with `S ≤ U/aᵘ`, `I ≤ U/r`, and `P ≤ U` factored separately.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Proposition 4. -/
theorem susceptible_drift_lower (p : Rates) (R : Responses) (q : RecruitmentRange) (load U : ℝ)
    (hLoad : lower q ≤ load) (x : State) (hx : x ∈ viable)
    (hU : mass p (max p.gamma p.r) x ≤ U) :
    lower q - R.f (U / max p.gamma p.r, 0, 0) * U - (p.mu + p.beta * (U / p.r)) * x.1 ≤
      (field p R.f R.g load x).1 := by
  have hs := hx.1
  have hi := hx.2.1
  have hz := hx.2.2
  have hSw := mul_nonneg (p.gamma_pos.le.trans (le_max_left p.gamma p.r)) hs
  have hIw := mul_nonneg p.r_pos.le hi
  have hzU : x.2.2 ≤ U := by unfold mass at hU; linarith
  have hiU : x.2.1 ≤ U / p.r := by
    apply (le_div_iff₀ p.r_pos).mpr
    unfold mass at hU
    rw [mul_comm]
    linarith
  have hf := response_le_at_cap R hx (susceptible_le_of_mass p x hx U hU)
  have hp := mul_le_mul hf hzU hz ((R.f_nonneg x hx).trans hf)
  have hI := mul_le_mul_of_nonneg_left hiU (mul_nonneg p.beta_pos.le hs)
  rcases x with ⟨s, i, z⟩
  simp only [field] at *
  nlinarith

/-- The infection and predator weighted total has no infected-predation transfer
term: that flux merely moves mass between its two summands.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Eq. (25). -/
theorem infectionPredator_field (p : Rates) (f g : State → ℝ) (load : ℝ) (x : State) :
    mass p 0 (field p f g load x) = (p.beta * x.1 - p.c) * (p.r * x.2.1) +
      (p.gamma * f x - p.delta1 - p.delta2 * x.2.2) * x.2.2 := by
  rw [mass_field]
  ring

/-- The predator-free total has the linear lower and upper inequalities used
for its absorbing band. Incidence cancels and does not alter the bound.

Derived here using the nonnegativity of both components and `μ < c`.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Eqs. (29)–(30). -/
theorem si_mass_bounds (p : Rates) (q : RecruitmentRange) (load : ℝ)
    (hLoad : load ∈ Icc (lower q) (upper q)) (x : ℝ × ℝ) (hx : 0 ≤ x) :
    lower q - p.c * (x.1 + x.2) ≤ (siField p load x).1 + (siField p load x).2 ∧
    (siField p load x).1 + (siField p load x).2 ≤ upper q - p.mu * (x.1 + x.2) := by
  rw [si_mass_field]
  have hS := mul_le_mul_of_nonneg_right p.mu_lt_c.le hx.1
  have hI := mul_le_mul_of_nonneg_right p.mu_lt_c.le hx.2
  constructor <;> nlinarith [hLoad.1, hLoad.2]

/-- Under a susceptible cap `L`, the SI infection rate has the upper bound
`−(c−β L)`. Strict `β L < c` is the condition for a positive decay margin.

Derived here from the infected equation of the predator-free model.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Proposition 9, Eq. (35). -/
theorem si_infection_decay (p : Rates) (load L : ℝ) (x : ℝ × ℝ) (hi : 0 ≤ x.2)
    (hL : x.1 ≤ L) : (siField p load x).2 ≤ -(p.c - p.beta * L) * x.2 := by
  have h := mul_le_mul_of_nonneg_left hL p.beta_pos.le
  have h' := mul_le_mul_of_nonneg_right (sub_le_sub_right h p.c) hi
  unfold siField
  nlinarith

/-- The common decay rate at a susceptible cap is the smaller of the infection
and predator mortality margins.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, proof of Proposition 5. -/
noncomputable def extinctionRate (p : Rates) (R : Responses) (L : ℝ) : ℝ :=
  min (p.c - p.beta * L) (p.delta1 - p.gamma * R.f (L, 0, 0))

/-- The common decay rate is positive exactly under the two strict thresholds.

Derived here to make the role of equality at either threshold explicit.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Proposition 5. -/
theorem extinctionRate_pos (p : Rates) (R : Responses) (L : ℝ) :
    0 < extinctionRate p R L ↔ p.beta * L < p.c ∧ p.gamma * R.f (L, 0, 0) < p.delta1 := by
  simp [extinctionRate, lt_min_iff]

/-- The infected-prey and predator total has a uniform negative drift margin
as soon as the susceptible stock is bounded by a cap with positive rate.

Derived here from Eq. (25); the inequality itself holds for any sign of the rate.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Proposition 5. -/
theorem infectionPredator_decay (p : Rates) (R : Responses) (load L : ℝ) (x : State)
    (hx : x ∈ viable) (hL : x.1 ≤ L) :
    mass p 0 (field p R.f R.g load x) ≤ -extinctionRate p R L * mass p 0 x := by
  have hi := hx.2.1
  have hz := hx.2.2
  have hi' := mul_le_mul_of_nonneg_left hL p.beta_pos.le
  have hp := mul_le_mul_of_nonneg_left (response_le_at_cap R hx hL) p.gamma_pos.le
  have hc : 0 ≤ p.delta2 * x.2.2 := mul_nonneg p.delta2_pos.le hz
  have hI : p.beta * x.1 - p.c ≤ -extinctionRate p R L := by
    have h := min_le_left (p.c - p.beta * L) (p.delta1 - p.gamma * R.f (L, 0, 0))
    unfold extinctionRate
    linarith
  have hP : p.gamma * R.f x - p.delta1 - p.delta2 * x.2.2 ≤ -extinctionRate p R L := by
    have h := min_le_right (p.c - p.beta * L) (p.delta1 - p.gamma * R.f (L, 0, 0))
    unfold extinctionRate
    linarith
  rw [infectionPredator_field, mass, zero_mul, zero_add, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hI (mul_nonneg p.r_pos.le hi))
    (mul_le_mul_of_nonneg_right hP hz)

/-- If the susceptible cap holds from `T` onwards, the nonnegative population
`r I + P` has the explicit exponential upper bound from its value at `T`.

Derived here with the existing scalar decay comparison applied to the weighted state.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, proof of Proposition 5. -/
theorem infectionPredator_exp_bound (p : Rates) (R : Responses) (load : ℝ → ℝ)
    (u : ℝ → State) (T L : ℝ) (hRate : 0 < extinctionRate p R L)
    (hDeriv : ∀ s ≥ T, HasDerivAt u (field p R.f R.g (load s) (u s)) s)
    (hState : ∀ s ≥ T, u s ∈ viable ∧ (u s).1 ≤ L) {t : ℝ} (ht : T ≤ t) :
    mass p 0 (u t) ≤ mass p 0 (u T) * Real.exp (-extinctionRate p R L * (t - T)) := by
  let w := fun s => mass p 0 (u s)
  let a := extinctionRate p R L
  let g := fun s => mass p 0 (field p R.f R.g (load s) (u s)) + a * w s
  have hw : ∀ s ≥ T, HasDerivAt w (-a * w s + g s) s := by
    intro s hs
    have h := hDeriv s hs
    have he : -a * w s + g s = mass p 0 (field p R.f R.g (load s) (u s)) := by
      dsimp [g]
      ring
    rw [he]
    have hi : HasDerivAt (fun t => (u t).2.1) (field p R.f R.g (load s) (u s)).2.1 s := by
      simpa using h.hasFDerivAt.snd.fst.hasDerivAt
    have hz : HasDerivAt (fun t => (u t).2.2) (field p R.f R.g (load s) (u s)).2.2 s := by
      simpa using h.hasFDerivAt.snd.snd.hasDerivAt
    have hsum := (hi.const_mul p.r).add hz
    have he' : ((fun t => p.r * (u t).2.1) + (fun t => (u t).2.2)) =
        fun t => p.r * (u t).2.1 + (u t).2.2 := funext fun t => Pi.add_apply _ _ t
    rw [he'] at hsum
    simpa [w, mass] using hsum
  have hg : ∀ s ≥ T, g s ≤ 0 := by
    intro s hs
    have h := infectionPredator_decay p R (load s) L (u s) (hState s hs).1 (hState s hs).2
    change _ ≤ -a * w s at h
    dsimp [g]
    linarith
  have h0 : 0 ≤ w T := by
    have H := (hState T le_rfl).1
    simp only [w, mass, zero_mul, zero_add]
    exact add_nonneg (mul_nonneg p.r_pos.le H.2.1) H.2.2
  have hb := MathlibExt.Analysis.ODE.ComparisonBounds.le_of_decay_from hRate
    (show (0 : ℝ) ≤ 0 from le_rfl) hw (fun _ _ => le_rfl) hg ht
  simpa [w, a, abs_of_nonneg h0] using hb

end Domains.Biology.Ecology.RandomPreyDisease
