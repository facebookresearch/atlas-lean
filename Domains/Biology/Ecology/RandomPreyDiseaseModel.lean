/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounded-recruitment predator–prey dynamics

The randomness enters the recruitment rate of an ordinary differential equation.
There is no dispersal term and no Brownian term or Itô correction.

Source: de Jesus, Silva and Vilarinho, <https://arxiv.org/abs/2007.10188v1>, Eq. (5).
-/

@[expose] public section

open Set

namespace Domains.Biology.Ecology.RandomPreyDisease

/-- Susceptible prey, infected prey, and predators, in that order.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, §3.1. -/
abbrev State := ℝ × ℝ × ℝ

/-- The nonnegative state space for the three populations.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Eq. (7). -/
def viable : Set State := {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2}

/-- The mortality, incidence, predation, and conversion rates in Eq. (5).

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, (H1) and §3.1. -/
structure Rates where
  mu : ℝ
  beta : ℝ
  eta : ℝ
  c : ℝ
  gamma : ℝ
  r : ℝ
  delta1 : ℝ
  delta2 : ℝ
  mu_pos : 0 < mu
  beta_pos : 0 < beta
  eta_pos : 0 < eta
  mu_lt_c : mu < c
  gamma_pos : 0 < gamma
  r_pos : 0 < r
  delta1_pos : 0 < delta1
  delta2_pos : 0 < delta2

/-- Susceptible and infected prey predation responses satisfying (H2).
The separate monotonicity conditions apply only on the nonnegative orthant.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, (H2). -/
structure Responses where
  f : State → ℝ
  g : State → ℝ
  local_f : ∀ x ∈ viable, ∃ U ∈ nhdsWithin x viable, ∃ K : NNReal, LipschitzOnWith K f U
  local_g : ∀ x ∈ viable, ∃ U ∈ nhdsWithin x viable, ∃ K : NNReal, LipschitzOnWith K g U
  f_nonneg : ∀ x ∈ viable, 0 ≤ f x
  g_nonneg : ∀ x ∈ viable, 0 ≤ g x
  f_s : ∀ {s s' i p : ℝ}, (s, i, p) ∈ viable → s ≤ s' → f (s, i, p) ≤ f (s', i, p)
  f_i : ∀ {s i i' p : ℝ}, (s, i, p) ∈ viable → i ≤ i' → f (s, i', p) ≤ f (s, i, p)
  f_p : ∀ {s i p p' : ℝ}, (s, i, p) ∈ viable → p ≤ p' → f (s, i, p') ≤ f (s, i, p)
  g_s : ∀ {s s' i p : ℝ}, (s, i, p) ∈ viable → s ≤ s' → g (s', i, p) ≤ g (s, i, p)
  g_i : ∀ {s i i' p : ℝ}, (s, i, p) ∈ viable → i ≤ i' → g (s, i', p) ≤ g (s, i, p)
  g_p : ∀ {s i p p' : ℝ}, (s, i, p) ∈ viable → p ≤ p' → g (s, i, p) ≤ g (s, i, p')
  f_zero : ∀ i p, 0 ≤ i → 0 ≤ p → f (0, i, p) = 0
  g_zero : ∀ s i, 0 ≤ s → 0 ≤ i → g (s, i, 0) = 0
  f_pos : ∀ s > 0, 0 < f (s, 0, 0)

/-- The positive lower and finite upper recruitment values from (H3).

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Eq. (6). -/
structure RecruitmentRange where
  center : ℝ
  amplitude : ℝ
  center_pos : 0 < center
  amplitude_pos : 0 < amplitude
  amplitude_lt_one : amplitude < 1

/-- The lower recruitment value `q₀(1−ε)`.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Eq. (6). -/
noncomputable def lower (q : RecruitmentRange) : ℝ := q.center * (1 - q.amplitude)

/-- The upper recruitment value `q₀(1+ε)`.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Eq. (6). -/
noncomputable def upper (q : RecruitmentRange) : ℝ := q.center * (1 + q.amplitude)

/-- The pathwise vector field at instantaneous recruitment `load`.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Eq. (5). -/
noncomputable def field (p : Rates) (f g : State → ℝ) (load : ℝ) (x : State) : State :=
  let (s, i, z) := x
  (load - p.mu * s - f x * z - p.beta * s * i,
    p.beta * s * i - p.eta * g x * i - p.c * i,
    p.gamma * f x * z + p.r * p.eta * g x * i - p.delta1 * z - p.delta2 * z ^ 2)

/-- The separate predator-free SI model. It agrees with the full dynamics on
its invariant predator-free face.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Eq. (28). -/
noncomputable def siField (p : Rates) (load : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (load - p.mu * x.1 - p.beta * x.1 * x.2, p.beta * x.1 * x.2 - p.c * x.2)

/-- At a zero population the corresponding velocity cannot point out of the orthant.

Derived here by evaluating the three faces. The infected and predator faces
have exactly zero normal component; the susceptible face has recruitment.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Lemma 1. -/
theorem inward_faces (p : Rates) (R : Responses) (load : ℝ) (s i z : ℝ)
    (hs : 0 ≤ s) (hi : 0 ≤ i) (hz : 0 ≤ z) :
    (field p R.f R.g load (0, i, z)).1 = load ∧
    (field p R.f R.g load (s, 0, z)).2.1 = 0 ∧
    (field p R.f R.g load (s, i, 0)).2.2 = 0 := by
  simp [field, R.f_zero i z hi hz, R.g_zero s i hs hi]

/-- The weighted population with weight `a` on susceptibles, `r` on infected
prey, and one on predators.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, §3.2 before Proposition 2. -/
noncomputable def mass (p : Rates) (a : ℝ) (x : State) : ℝ := a * x.1 + p.r * x.2.1 + x.2.2

/-- Weighted drift identity: infected-prey predation cancels exactly; the other
transfer terms cancel only if their conversion weights agree.

Derived here for any susceptible weight `a`.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Eqs. (10), (13) and (25). -/
theorem mass_field (p : Rates) (f g : State → ℝ) (load a : ℝ) (x : State) :
    mass p a (field p f g load x) =
      a * load - a * p.mu * x.1 - p.r * p.c * x.2.1 - p.delta1 * x.2.2 -
        p.delta2 * x.2.2 ^ 2 + (p.gamma - a) * f x * x.2.2 +
        p.beta * (p.r - a) * x.1 * x.2.1 := by
  rcases x with ⟨s, i, z⟩
  simp only [mass, field]
  ring

/-- The corresponding SI total cancels the incidence flux with no weights.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Eqs. (29)–(30). -/
theorem si_mass_field (p : Rates) (load : ℝ) (x : ℝ × ℝ) :
    (siField p load x).1 + (siField p load x).2 = load - p.mu * x.1 - p.c * x.2 := by
  simp [siField]

/-- The upper mass threshold using the smaller of natural prey death and linear
predator death. Its denominator is strictly positive by the rate conditions.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, §3.2 before Eq. (9). -/
noncomputable def upperMass (p : Rates) (q : RecruitmentRange) : ℝ :=
  max p.gamma p.r * upper q / min p.mu p.delta1

/-- The lower mass threshold after the upper mass has entered its slack bound.
The lower threshold is clamped at zero rather than asserted to be positive.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, §3.2 before Eq. (9). -/
noncomputable def lowerMass (p : Rates) (q : RecruitmentRange) (ε : ℝ) : ℝ :=
  max 0 ((min p.gamma p.r * lower q - p.delta2 * (upperMass p q + ε) ^ 2) / max p.c p.delta1)

/-- The deterministic invariant regions from Eq. (9). Finite-time pullback
absorption is asserted for positive slack, not for the zero-slack boundary.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Propositions 2–3. -/
def region (p : Rates) (q : RecruitmentRange) (ε : ℝ) : Set State :=
  {x ∈ viable | lowerMass p q ε ≤ mass p (min p.gamma p.r) x ∧
    mass p (max p.gamma p.r) x ≤ upperMass p q + ε}

/-- The susceptible component cannot exceed the upper weighted population
bound divided by its own weight.

Derived here using nonnegative infected and predator populations.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, proofs of Propositions 4–5. -/
theorem susceptible_le_of_mass (p : Rates) (x : State) (hx : x ∈ viable) (U : ℝ)
    (hU : mass p (max p.gamma p.r) x ≤ U) : x.1 ≤ U / max p.gamma p.r := by
  rcases hx with ⟨_, hi, hz⟩
  apply (le_div_iff₀ (p.gamma_pos.trans_le (le_max_left _ _))).mpr
  unfold mass at hU
  have h := mul_nonneg p.r_pos.le hi
  rw [mul_comm]
  linarith

/-- Under the upper recruitment value, the upper weighted mass obeys the
linear dissipative estimate of Eq. (11).

Derived here with all conversion and death-rate comparisons explicit.

Source: de Jesus et al., <https://arxiv.org/abs/2007.10188v1>, Eq. (11). -/
theorem upper_mass_drift (p : Rates) (R : Responses) (q : RecruitmentRange) (load : ℝ)
    (hLoad : load ≤ upper q) (x : State) (hx : x ∈ viable) :
    mass p (max p.gamma p.r) (field p R.f R.g load x) ≤
      max p.gamma p.r * upper q - min p.mu p.delta1 * mass p (max p.gamma p.r) x := by
  let a := max p.gamma p.r
  let k := min p.mu p.delta1
  have hs := hx.1
  have hi := hx.2.1
  have hz := hx.2.2
  have ha : 0 ≤ a := p.gamma_pos.le.trans (le_max_left _ _)
  have hr := mul_le_mul_of_nonneg_left hLoad ha
  have hS := mul_le_mul_of_nonneg_right (min_le_left p.mu p.delta1) (mul_nonneg ha hs)
  have hI := mul_le_mul_of_nonneg_right ((min_le_left p.mu p.delta1).trans p.mu_lt_c.le)
    (mul_nonneg p.r_pos.le hi)
  have hP := mul_le_mul_of_nonneg_right (min_le_right p.mu p.delta1) hz
  have hf : (p.gamma - a) * R.f x * x.2.2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_left _ _)) (R.f_nonneg x hx)) hz
  have hb : p.beta * (p.r - a) * x.1 * x.2.1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos p.beta_pos.le (sub_nonpos.mpr (le_max_right _ _))) hs) hi
  rw [mass_field]
  change _ ≤ a * upper q - k * mass p a x
  unfold mass
  nlinarith [mul_nonneg p.delta2_pos.le (sq_nonneg x.2.2)]

end Domains.Biology.Ecology.RandomPreyDisease
