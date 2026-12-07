/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ICUConstrainedSIR
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.ODE.Gronwall

/-!
# Barrier of the admissible and robust invariant sets for the SIR infection cap

Normalized susceptible and infectious proportions `S, I` evolve under a contact rate
`β(t) ∈ [β_min, β_max]`, `0 < β_min ≤ β_max` (`IsContactRate`, Borel measurable), that should
keep the infectious proportion below a hard cap `I_max`:

  `S' = -β(t) S I`,   `I' = β(t) S I - γ I`,   `I(t) ≤ I_max`,

with recovery rate `γ > 0`. Trajectories are Carathéodory solutions (`IsTrajectory`): those of
the base ICU model `ICUConstrainedSIR.IsSolution` with transmission rate `β_max` and contact
reduction `β_max - β(t)`. On `G_Π = {(S, I) : S ≥ 0, I ≥ 0, S + I ≤ 1, I ≤ I_max}`
(`stateSpace`), the admissible set `𝒜` (`admissibleSet`) holds the initial states from which some
input keeps `I ≤ I_max` for all `t ≥ 0`, and the maximal robust positively invariant set `ℳ`
(`robustSet`) those from which every input does. For `σ > 0`,
`Φ_σ = ICUConstrainedSIR.boundary σ I_max` is `I_max` for `S < σ` and, for `S ≥ σ`, the level curve
`S + I - σ log S = σ + I_max - σ log σ` through `(σ, I_max)`.

## Main results

* `admissibleSet_eq`, `robustSet_eq`: `𝒜` (resp. `ℳ`) consists of the points of `G_Π` with
  `I = 0` or `I ≤ Φ_σ(S)`, `σ = γ / β_min` (resp. `σ = γ / β_max`);
  `robustSet_subset_admissibleSet`: `ℳ ⊆ 𝒜`.
* `frontier_admissibleSet_inter`, `frontier_robustSet_inter`: inside
  `{0 < S, 0 < I, S + I < 1, I < I_max}` the boundary of `𝒜` (resp. `ℳ`) is the arc `I = Φ_σ(S)`,
  `S > σ`. `axes_subset_frontier_admissibleSet`, `axes_subset_frontier_robustSet`: the segments
  `I = 0`, `0 ≤ S ≤ 1` and `S = 0`, `0 ≤ I ≤ I_max` lie on these boundaries.
* `mem_frontier_admissibleSet_iff`, `mem_frontier_robustSet_iff`, `IsTrajectory.exists_hit_iff`:
  that arc is the trajectory of the constant input `β_min` (resp. `β_max`) that reaches the cap
  at `(σ, I_max)`. `IsTrajectory.infected_eq_boundary`: up to that time it follows `I = Φ_σ(S)`;
  `IsTrajectory.infected_lt_of_ne`: `I < I_max` at every other time;
  `IsTrajectory.hasDerivAt_contact`: at contact `I' = 0` and the derivative of `β S I - γ I` is
  `-γ β I_max²`.
* `isLeast_capRate_iff`, `isGreatest_capRate_iff`: on the cap, the least (resp. greatest) value
  of `β S I_max - γ I_max` over `β ∈ [β_min, β_max]` is `0` exactly at `S = γ / β_min`
  (resp. `S = γ / β_max`).
* `IsTrajectory.hasDerivAt_adjoint`, `IsTrajectory.adjoint_unique`: along such a trajectory,
  `λ = (1 - σ / S, 1)` solves the adjoint equation `λ₁' = β I (λ₁ - λ₂)`,
  `λ₂' = β S (λ₁ - λ₂) + γ λ₂`, and it is the only solution on `(0, t̄]` with `λ(t̄) = (0, 1)`.
  `IsTrajectory.switching_pos`: the switching function `λ₂ - λ₁` is positive.
  `isLeast_hamiltonian`, `isGreatest_hamiltonian`: with this `λ` the Hamiltonian `λᵀ f(x, β)` has
  least value `0` over `[β_min, β_max]` at `β_min` when `σ = γ / β_min`, and greatest value `0`
  at `β_max` when `σ = γ / β_max`.
* `eq_zero_of_switching_eq_zero`: an adjoint whose switching function vanishes on an open set
  vanishes there (no singular arcs).
* For the SEIR model `S' = -β S I`, `E' = β S I - η E`, `I' = η E - γ I` with
  `γ(t) ∈ [γ_min, γ_max]`: `seir_isLeast_capRate_iff`, `seir_isGreatest_capRate_iff` (on the cap
  the least, resp. greatest, value of `η E - γ I_max` over `γ` is `0` exactly at
  `E = γ_max I_max / η`, resp. `E = γ_min I_max / η`); `seir_eq_zero_of_switching_eq_zero`,
  `seir_eq_zero_of_removalSwitching_eq_zero` (no singular arcs); `seir_contact` (with constant
  inputs near contact and `β S < γ`, `I' = 0`, the derivative of `η E - γ I` is
  `η I_max (β S - γ)`, and `I < I_max` just before contact).

The general necessary conditions of barrier theory (Theorem 3.1 of the source) are not
formalized: for the SIR model the barrier is described directly, and for the SEIR model only the
pointwise and local statements above are stated.

## References

* W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
  Invariant Sets*, arXiv:2109.05754 (2021); PLOS ONE 16(9) (2021) e0257598. Numbering from the
  preprint arXiv:2109.05754v1: Definitions 3.1 and 3.3, Theorem 3.1, Propositions 4.1–4.4,
  Remark 4.2 and Propositions 5.1–5.2.
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Domains.Biology.Epidemiology.SIRInfectionCapBarrier

open ICUConstrainedSIR (boundary threshold firstIntegral triangle boundary_of_lt boundary_of_le
  boundary_eq_iff continuous_boundary firstIntegral_boundary)

/-! ### Setting -/

/-- **Contact-rate input.** A contact rate with bounds `βmin ≤ βmax` is a Borel-measurable
function `β : ℝ → ℝ` with `βmin ≤ β(t) ≤ βmax` at every time `t`: `βmax` is the nominal contact rate
and `βmin` the strongest feasible social distancing.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Section 4.1, eq. (21). Section 3 takes
Lebesgue-measurable inputs; here they are Borel measurable. -/
structure IsContactRate (βmin βmax : ℝ) (b : ℝ → ℝ) : Prop where
  /-- The input is Borel measurable. -/
  measurable : Measurable b
  /-- The input is at least `βmin`. -/
  lower : ∀ t, βmin ≤ b t
  /-- The input is at most `βmax`. -/
  upper : ∀ t, b t ≤ βmax

/-- **Trajectory under a contact-rate input.** `(S, I)` solves `S' = -β(t) S I`,
`I' = β(t) S I - γ I` on `[0, ∞)` in the Carathéodory sense: it is a trajectory
(`ICUConstrainedSIR.IsSolution`) of the base ICU model with transmission rate `βmax` and contact
reduction `u(t) = βmax - β(t)`, so that only `βmax - u(t) = β(t)` enters. `isTrajectory_iff` spells
out the continuity and the integrated equations.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Section 4.1, eqs. (19)–(20), with
absolutely continuous integral curves as in Section 3, assumption (A2). -/
def IsTrajectory (βmax γ : ℝ) (b S I : ℝ → ℝ) : Prop :=
  ICUConstrainedSIR.IsSolution βmax γ (fun t => βmax - b t) S I

/-- **Constrained state space.** `G_Π = {(S, I) : S ≥ 0, I ≥ 0, S + I ≤ 1, I ≤ I_max}`: the
projection to `(S, I)` of the simplex `Π` of eq. (4), cut by the infection cap
`g(S, I) = I - I_max ≤ 0`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Section 4.1 (the set `G_Π = G ∩ Π`). -/
def stateSpace (Imax : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 ∧ x.2 ≤ Imax}

/-- **Admissible set.** `𝒜` is the set of initial states of `G_Π` from which some contact-rate input
has a trajectory with `I(t) ≤ I_max` for all `t ≥ 0`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Definition 3.1, for the constrained SIR
model (19)–(21). -/
def admissibleSet (βmin βmax γ Imax : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ stateSpace Imax ∧ ∃ b, IsContactRate βmin βmax b ∧ ∃ S I, IsTrajectory βmax γ b S I ∧
    S 0 = x.1 ∧ I 0 = x.2 ∧ ∀ t, 0 ≤ t → I t ≤ Imax}

/-- **Maximal robust positively invariant set.** `ℳ` is the set of initial states of `G_Π` from
which every trajectory of every contact-rate input satisfies `I(t) ≤ I_max` for all `t ≥ 0`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Definition 3.3 (the equivalent description
of `ℳ`), for the constrained SIR model (19)–(21). -/
def robustSet (βmin βmax γ Imax : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ stateSpace Imax ∧ ∀ b, IsContactRate βmin βmax b → ∀ S I, IsTrajectory βmax γ b S I →
    S 0 = x.1 → I 0 = x.2 → ∀ t, 0 ≤ t → I t ≤ Imax}

/-! ### The inputs and trajectories of the base ICU model -/

section Bridge

variable {βmin βmax γ : ℝ} {b S I : ℝ → ℝ}

/-- **Contact rates as ICU controls.** `β` is a contact rate with bounds `βmin ≤ βmax` exactly
when `u = βmax - β` is an admissible control of the base ICU model with bound `βmax - βmin`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Section 4.1, eq. (21). -/
theorem isContactRate_iff : IsContactRate βmin βmax b ↔
    ICUConstrainedSIR.IsAdmissible (βmax - βmin) (fun t => βmax - b t) := by
  constructor
  · rintro ⟨hm, hl, hu⟩
    exact ⟨measurable_const.sub hm, fun t => by linarith [hu t], fun t => by linarith [hl t]⟩
  · rintro ⟨hm, hn, hle⟩
    have hm' := (measurable_const (a := βmax)).sub hm
    refine ⟨by convert hm' using 1; funext t; simp, fun t => by linarith [hle t],
      fun t => by linarith [hn t]⟩

/-- **Integral equations of a trajectory.** `IsTrajectory βmax γ β S I` holds exactly when `S`
and `I` are continuous on `[0, ∞)` and, for every `t ≥ 0`, `S(t) = S(0) - ∫₀ᵗ β S I` and
`I(t) = I(0) + ∫₀ᵗ (β S I - γ I)`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Section 4.1, eqs. (19)–(20). -/
theorem isTrajectory_iff : IsTrajectory βmax γ b S I ↔
    ContinuousOn S (Ici 0) ∧ ContinuousOn I (Ici 0) ∧
      (∀ t, 0 ≤ t → S t = S 0 - ∫ τ in (0 : ℝ)..t, b τ * S τ * I τ) ∧
      ∀ t, 0 ≤ t → I t = I 0 + ∫ τ in (0 : ℝ)..t, (b τ * S τ * I τ - γ * I τ) := by
  unfold IsTrajectory
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun t ht => by simpa only [sub_sub_cancel] using h3 t ht,
      fun t ht => by simpa only [sub_sub_cancel] using h4 t ht⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun t ht => by simpa only [sub_sub_cancel] using h3 t ht,
      fun t ht => by simpa only [sub_sub_cancel] using h4 t ht⟩

private theorem mem_triangle_of {s i : ℝ} (hs : 0 < s) (hi : 0 < i) (h : s + i ≤ 1) :
    (s, i) ∈ triangle :=
  ⟨⟨hs, by linarith⟩, ⟨hi, by linarith⟩, h⟩

private theorem threshold_sub (βmax γ c : ℝ) : threshold βmax γ (βmax - c) = γ / c := by
  unfold threshold; rw [sub_sub_cancel]

/-- From `I(0) = 0`, the infectives vanish. -/
private theorem infected_eq_zero (hb : IsContactRate βmin βmax b)
    (h : IsTrajectory βmax γ b S I) (hI0 : I 0 = 0) {t : ℝ} (ht : 0 ≤ t) : I t = 0 := by
  have h' : ICUConstrainedSIR.IsSolution βmax γ (fun t => βmax - b t) S I := h
  rw [h'.i_eq_mul_exp (isContactRate_iff.1 hb) ht, hI0, zero_mul]

/-- From `S(0) = 0`, the infectives do not increase. -/
private theorem infected_le_of_susceptible_zero (hγ : 0 ≤ γ) (hb : IsContactRate βmin βmax b)
    (h : IsTrajectory βmax γ b S I) (hS0 : S 0 = 0) (hI0 : 0 ≤ I 0) {t : ℝ} (ht : 0 ≤ t) :
    I t ≤ I 0 := by
  have h' : ICUConstrainedSIR.IsSolution βmax γ (fun t => βmax - b t) S I := h
  have hu := isContactRate_iff.1 hb
  have hS : ∀ τ, 0 ≤ τ → S τ = 0 := fun τ hτ => by
    rw [h'.s_eq_mul_exp hu hτ, hS0, zero_mul]
  rw [h'.i_eq_mul_exp hu ht]
  refine mul_le_of_le_one_right hI0 (exp_le_one_iff.2 ?_)
  calc ∫ τ in (0 : ℝ)..t, ((βmax - (βmax - b τ)) * S τ - γ)
      = ∫ τ in (0 : ℝ)..t, -γ := by
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        rw [uIcc_of_le ht] at hτ
        simp only [hS τ hτ.1, mul_zero, zero_sub]
    _ = t * -γ := by simp
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (neg_nonpos.2 hγ)

end Bridge

/-! ### The admissible and robust sets -/

section Sets

variable {βmin βmax γ Imax : ℝ}

/-- **Characterization of the admissible set.** For `γ > 0` and `0 < βmin ≤ βmax`,
`𝒜 = {x ∈ G_Π : I = 0 ∨ I ≤ Φ(S)}` with `Φ = boundary (γ / βmin) I_max`: from every other state
of `G_Π`, every trajectory of every contact-rate input breaches the cap.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Proposition 4.2 and Remark 4.2. -/
theorem admissibleSet_eq (hγ : 0 < γ) (hβmin : 0 < βmin) (hβ : βmin ≤ βmax) :
    admissibleSet βmin βmax γ Imax =
      {x | x ∈ stateSpace Imax ∧ (x.2 = 0 ∨ x.2 ≤ boundary (γ / βmin) Imax x.1)} := by
  have huβ : βmax - βmin < βmax := by linarith
  have hσ : 0 < γ / βmin := div_pos hγ hβmin
  ext ⟨s₀, i₀⟩
  simp only [admissibleSet, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, b, hb, S, I, h, hS, hI, hle⟩
    refine ⟨hx, ?_⟩
    obtain ⟨hs0, hi0, hsum, hiM⟩ : 0 ≤ s₀ ∧ 0 ≤ i₀ ∧ s₀ + i₀ ≤ 1 ∧ i₀ ≤ Imax := hx
    rcases hi0.eq_or_lt with hi | hi
    · exact Or.inl hi.symm
    right
    rcases hs0.eq_or_lt with hs | hs
    · rw [← hs, boundary_of_lt hσ]; exact hiM
    · by_contra hlt
      rw [not_le] at hlt
      have h' : ICUConstrainedSIR.IsSolution βmax γ (fun t => βmax - b t) S I := h
      obtain ⟨t, ht, hlt'⟩ := h'.exists_lt_of_boundary_lt (isContactRate_iff.1 hb) huβ hγ
        (by rw [hS, hI]; exact mem_triangle_of hs hi hsum)
        (by rw [threshold_sub, hS, hI]; exact hlt)
      exact (hle t ht).not_gt hlt'
  · rintro ⟨hx, hcase⟩
    obtain ⟨S, I, h, hS, hI⟩ :=
      ICUConstrainedSIR.exists_isSolution_const (β := βmax) hγ.le (βmax - βmin) hx.1 hx.2.1
    have hb : IsContactRate βmin βmax fun _ => βmin :=
      ⟨measurable_const, fun _ => le_rfl, fun _ => hβ⟩
    refine ⟨hx, fun _ => βmin, hb, S, I, h, hS, hI, fun t ht => ?_⟩
    rcases hcase with hi | hle
    · rw [infected_eq_zero hb h (hI.trans hi) ht]
      exact hi ▸ hx.2.2.2
    rcases hx.1.eq_or_lt with hs | hs
    · exact (infected_le_of_susceptible_zero hγ.le hb h (hS.trans hs.symm)
        (hI ▸ hx.2.1) ht).trans (hI ▸ hx.2.2.2)
    have hu : ICUConstrainedSIR.IsAdmissible (βmax - βmin) fun _ => βmax - βmin :=
      ⟨measurable_const, fun _ => by linarith, fun _ => le_rfl⟩
    exact ICUConstrainedSIR.IsSolution.le_of_le_boundary hu huβ hγ h (hS ▸ hs) (hI ▸ hx.2.1)
      huβ (fun _ => le_rfl) (by rw [threshold_sub, hS, hI]; exact hle) ht

/-- **Characterization of the robust set.** For `γ > 0` and `0 < βmin ≤ βmax`,
`ℳ = {x ∈ G_Π : I = 0 ∨ I ≤ Φ(S)}` with `Φ = boundary (γ / βmax) I_max`: from every other state
of `G_Π`, some contact-rate input has a trajectory that breaches the cap.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Proposition 5.1 and Remark 4.2. -/
theorem robustSet_eq (hγ : 0 < γ) (hβmin : 0 < βmin) (hβ : βmin ≤ βmax) :
    robustSet βmin βmax γ Imax =
      {x | x ∈ stateSpace Imax ∧ (x.2 = 0 ∨ x.2 ≤ boundary (γ / βmax) Imax x.1)} := by
  have hβmax : 0 < βmax := hβmin.trans_le hβ
  have hσ : 0 < γ / βmax := div_pos hγ hβmax
  ext ⟨s₀, i₀⟩
  simp only [robustSet, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨hx, ?_⟩
    obtain ⟨hs0, hi0, hsum, hiM⟩ : 0 ≤ s₀ ∧ 0 ≤ i₀ ∧ s₀ + i₀ ≤ 1 ∧ i₀ ≤ Imax := hx
    rcases hi0.eq_or_lt with hi | hi
    · exact Or.inl hi.symm
    right
    rcases hs0.eq_or_lt with hs | hs
    · rw [← hs, boundary_of_lt hσ]; exact hiM
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨S, I, h, hS, hI⟩ :=
        ICUConstrainedSIR.exists_isSolution_const (β := βmax) hγ.le (βmax - βmax) hs.le hi.le
      have hle := hall (fun _ => βmax) ⟨measurable_const, fun _ => hβ, fun _ => le_rfl⟩ S I h hS hI
      have hu : ICUConstrainedSIR.IsAdmissible (βmax - βmax) fun _ => βmax - βmax :=
        ⟨measurable_const, fun _ => by simp, fun _ => le_rfl⟩
      obtain ⟨t, ht, hlt'⟩ := h.exists_lt_of_boundary_lt hu (by linarith) hγ
        (by rw [hS, hI]; exact mem_triangle_of hs hi hsum)
        (by rw [threshold_sub, hS, hI]; exact hlt)
      exact (hle t ht).not_gt hlt'
  · rintro ⟨hx, hcase⟩
    refine ⟨hx, fun b hb S I h hS hI t ht => ?_⟩
    rcases hcase with hi | hle
    · rw [infected_eq_zero hb h (hI.trans hi) ht]
      exact hi ▸ hx.2.2.2
    rcases hx.1.eq_or_lt with hs | hs
    · exact (infected_le_of_susceptible_zero hγ.le hb h (hS.trans hs.symm)
        (hI ▸ hx.2.1) ht).trans (hI ▸ hx.2.2.2)
    have h' : ICUConstrainedSIR.IsSolution βmax γ (fun t => βmax - b t) S I := h
    have hu := isContactRate_iff.1 hb
    exact h'.le_of_le_boundary hu (by linarith) hγ (hS ▸ hs) (hI ▸ hx.2.1) hβmax
      (fun t => by linarith [hb.upper t])
      (by rw [show threshold βmax γ 0 = γ / βmax by simp [threshold], hS, hI]; exact hle) ht

/-- **The robust set lies in the admissible set.** For `γ > 0` and `0 < βmin ≤ βmax`,
`ℳ ⊆ 𝒜`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Section 3 (after Definition 3.3). -/
theorem robustSet_subset_admissibleSet (hγ : 0 < γ) (hβmin : 0 < βmin) (hβ : βmin ≤ βmax) :
    robustSet βmin βmax γ Imax ⊆ admissibleSet βmin βmax γ Imax := by
  rw [robustSet_eq hγ hβmin hβ, admissibleSet_eq hγ hβmin hβ]
  rintro x ⟨hx, h | h⟩
  · exact ⟨hx, Or.inl h⟩
  · exact ⟨hx, Or.inr (h.trans (ICUConstrainedSIR.boundary_mono (div_pos hγ (hβmin.trans_le hβ))
      (div_le_div_of_nonneg_left hγ.le hβmin hβ) _))⟩

end Sets

/-! ### The barrier -/

section Frontier

variable {βmin βmax γ Imax : ℝ}

private theorem frontier_inter_eq {σ Imax : ℝ} (hσ : 0 < σ) :
    frontier {x : ℝ × ℝ | x ∈ stateSpace Imax ∧ (x.2 = 0 ∨ x.2 ≤ boundary σ Imax x.1)} ∩
        {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1 ∧ x.2 < Imax} =
      {x | (0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1 ∧ x.2 < Imax) ∧ σ < x.1 ∧
        x.2 = boundary σ Imax x.1} := by
  set T := {x : ℝ × ℝ | x ∈ stateSpace Imax ∧ (x.2 = 0 ∨ x.2 ≤ boundary σ Imax x.1)} with hT
  set U := {x : ℝ × ℝ | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1 ∧ x.2 < Imax} with hU
  have hΦ : Continuous fun x : ℝ × ℝ => boundary σ Imax x.1 :=
    (continuous_boundary hσ).comp continuous_fst
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const
      continuous_snd).inter ((isOpen_lt (continuous_fst.add continuous_snd)
        continuous_const).inter (isOpen_lt continuous_snd continuous_const)))
  have hmemT : ∀ x ∈ U, x ∈ T ↔ x.2 ≤ boundary σ Imax x.1 := by
    rintro x ⟨hs, hi, hsum, hiM⟩
    constructor
    · rintro ⟨-, h | h⟩
      · exact absurd h hi.ne'
      · exact h
    · exact fun h => ⟨⟨hs.le, hi.le, hsum.le, hiM.le⟩, Or.inr h⟩
  ext x
  constructor
  · rintro ⟨hfr, hxU⟩
    rw [frontier, Set.mem_sdiff] at hfr
    have hx2 : x.2 = boundary σ Imax x.1 := by
      rcases lt_trichotomy x.2 (boundary σ Imax x.1) with hlt | heq | hgt
      · exfalso
        have hV : IsOpen (U ∩ {y | y.2 < boundary σ Imax y.1}) :=
          hUo.inter (isOpen_lt continuous_snd hΦ)
        have hsub : U ∩ {y | y.2 < boundary σ Imax y.1} ⊆ T := fun y hy => (hmemT y hy.1).2 hy.2.le
        exact hfr.2 (interior_maximal hsub hV ⟨hxU, hlt⟩)
      · exact heq
      · exfalso
        have hV : IsOpen (U ∩ {y | boundary σ Imax y.1 < y.2}) :=
          hUo.inter (isOpen_lt hΦ continuous_snd)
        obtain ⟨y, hyV, hyT⟩ := mem_closure_iff.1 hfr.1 _ hV ⟨hxU, hgt⟩
        exact absurd ((hmemT y hyV.1).1 hyT) (not_le.2 hyV.2)
    refine ⟨hxU, not_le.1 fun hle => ?_, hx2⟩
    exact hxU.2.2.2.ne (hx2.trans ((boundary_eq_iff hσ).2 hle))
  · rintro ⟨hxU, -, hx2⟩
    refine ⟨?_, hxU⟩
    rw [frontier, Set.mem_sdiff]
    refine ⟨subset_closure ((hmemT x hxU).2 hx2.le), fun hint => ?_⟩
    have ht : Tendsto (fun ε : ℝ => (x.1, x.2 + ε)) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous fun ε : ℝ => (x.1, x.2 + ε) := by fun_prop
      have := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    obtain ⟨ε, hεT, hε⟩ :=
      ((ht.eventually (mem_interior_iff_mem_nhds.1 hint)).and self_mem_nhdsWithin).exists
    rcases hεT with ⟨-, h0 | hle⟩
    · simp only at h0; linarith [hxU.2.1, mem_Ioi.1 hε]
    · simp only at hle; linarith [mem_Ioi.1 hε]

private theorem axes_subset_frontier {σ Imax : ℝ} (hσ : 0 < σ) (hI : 0 ≤ Imax)
    (hI1 : Imax ≤ 1) :
    {x : ℝ × ℝ | x.2 = 0 ∧ 0 ≤ x.1 ∧ x.1 ≤ 1} ∪ {x | x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ Imax} ⊆
      frontier {x : ℝ × ℝ | x ∈ stateSpace Imax ∧ (x.2 = 0 ∨ x.2 ≤ boundary σ Imax x.1)} := by
  rintro ⟨s, i⟩ (⟨hi, hs0, hs1⟩ | ⟨hs, hi0, hiM⟩)
  · simp only at hi hs0 hs1
    subst hi
    rw [frontier, Set.mem_sdiff]
    refine ⟨subset_closure ⟨⟨hs0, le_rfl, by linarith, hI⟩, Or.inl rfl⟩, fun hint => ?_⟩
    have ht : Tendsto (fun ε : ℝ => (s, -ε)) (𝓝[>] 0) (𝓝 (s, 0)) := by
      have hc : Continuous fun ε : ℝ => (s, -ε) := by fun_prop
      have := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    obtain ⟨ε, hεT, hε⟩ :=
      ((ht.eventually (mem_interior_iff_mem_nhds.1 hint)).and self_mem_nhdsWithin).exists
    have := hεT.1.2.1
    simp only at this
    linarith [mem_Ioi.1 hε]
  · simp only at hs hi0 hiM
    subst hs
    rw [frontier, Set.mem_sdiff]
    refine ⟨subset_closure ⟨⟨le_rfl, hi0, by linarith, hiM⟩, Or.inr ?_⟩, fun hint => ?_⟩
    · rw [boundary_of_lt hσ]; exact hiM
    have ht : Tendsto (fun ε : ℝ => (-ε, i)) (𝓝[>] 0) (𝓝 (0, i)) := by
      have hc : Continuous fun ε : ℝ => (-ε, i) := by fun_prop
      have := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    obtain ⟨ε, hεT, hε⟩ :=
      ((ht.eventually (mem_interior_iff_mem_nhds.1 hint)).and self_mem_nhdsWithin).exists
    have := hεT.1.1
    simp only at this
    linarith [mem_Ioi.1 hε]

/-- **Barrier of the admissible set.** For `γ > 0` and `0 < βmin ≤ βmax`, inside the open region
`{0 < S, 0 < I, S + I < 1, I < I_max}` the boundary of `𝒜` is the arc of points with
`S > γ / βmin` and `I = Φ(S)`, `Φ = boundary (γ / βmin) I_max`: the level curve of
`S + I - (γ / βmin) log S` that touches the cap at `(γ / βmin, I_max)`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Proposition 4.2. -/
theorem frontier_admissibleSet_inter (hγ : 0 < γ) (hβmin : 0 < βmin) (hβ : βmin ≤ βmax) :
    frontier (admissibleSet βmin βmax γ Imax) ∩
        {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1 ∧ x.2 < Imax} =
      {x | (0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1 ∧ x.2 < Imax) ∧ γ / βmin < x.1 ∧
        x.2 = boundary (γ / βmin) Imax x.1} := by
  rw [admissibleSet_eq hγ hβmin hβ]
  exact frontier_inter_eq (div_pos hγ hβmin)

/-- **Barrier of the robust set.** For `γ > 0` and `0 < βmin ≤ βmax`, inside the open region
`{0 < S, 0 < I, S + I < 1, I < I_max}` the boundary of `ℳ` is the arc of points with
`S > γ / βmax` and `I = Φ(S)`, `Φ = boundary (γ / βmax) I_max`: the level curve of
`S + I - (γ / βmax) log S` that touches the cap at `(γ / βmax, I_max)`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Proposition 5.1. -/
theorem frontier_robustSet_inter (hγ : 0 < γ) (hβmin : 0 < βmin) (hβ : βmin ≤ βmax) :
    frontier (robustSet βmin βmax γ Imax) ∩
        {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1 ∧ x.2 < Imax} =
      {x | (0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1 ∧ x.2 < Imax) ∧ γ / βmax < x.1 ∧
        x.2 = boundary (γ / βmax) Imax x.1} := by
  rw [robustSet_eq hγ hβmin hβ]
  exact frontier_inter_eq (div_pos hγ (hβmin.trans_le hβ))

/-- **The axes lie on the boundary of the admissible set.** For `γ > 0`, `0 < βmin ≤ βmax` and
`0 ≤ I_max ≤ 1`, the segment `I = 0`, `0 ≤ S ≤ 1` and the segment `S = 0`, `0 ≤ I ≤ I_max` lie on
the boundary of `𝒜`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Remark 4.2. -/
theorem axes_subset_frontier_admissibleSet (hγ : 0 < γ) (hβmin : 0 < βmin) (hβ : βmin ≤ βmax)
    (hI : 0 ≤ Imax) (hI1 : Imax ≤ 1) :
    {x : ℝ × ℝ | x.2 = 0 ∧ 0 ≤ x.1 ∧ x.1 ≤ 1} ∪ {x | x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ Imax} ⊆
      frontier (admissibleSet βmin βmax γ Imax) := by
  rw [admissibleSet_eq hγ hβmin hβ]
  exact axes_subset_frontier (div_pos hγ hβmin) hI hI1

/-- **The axes lie on the boundary of the robust set.** For `γ > 0`, `0 < βmin ≤ βmax` and
`0 ≤ I_max ≤ 1`, the segment `I = 0`, `0 ≤ S ≤ 1` and the segment `S = 0`, `0 ≤ I ≤ I_max` lie on
the boundary of `ℳ`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Section 5.1 (Remark 4.2 for `ℳ`). -/
theorem axes_subset_frontier_robustSet (hγ : 0 < γ) (hβmin : 0 < βmin) (hβ : βmin ≤ βmax)
    (hI : 0 ≤ Imax) (hI1 : Imax ≤ 1) :
    {x : ℝ × ℝ | x.2 = 0 ∧ 0 ≤ x.1 ∧ x.1 ≤ 1} ∪ {x | x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ Imax} ⊆
      frontier (robustSet βmin βmax γ Imax) := by
  rw [robustSet_eq hγ hβmin hβ]
  exact axes_subset_frontier (div_pos hγ (hβmin.trans_le hβ)) hI hI1

end Frontier

/-! ### The barrier as a trajectory of an extreme constant input -/

section Trajectory

variable {βmax γ β₀ Imax : ℝ} {S I : ℝ → ℝ}

/-- Classical derivatives along a constant input, at positive times. -/
private theorem hasDerivAt_of_const (h : IsTrajectory βmax γ (fun _ => β₀) S I) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt S (-(β₀ * S t * I t)) t ∧ HasDerivAt I (β₀ * S t * I t - γ * I t) t := by
  obtain ⟨hcS, hcI, hS, hI⟩ := isTrajectory_iff.1 h
  have h1 : ContinuousOn (fun τ => β₀ * S τ * I τ) (Ici 0) := by fun_prop
  have h2 : ContinuousOn (fun τ => β₀ * S τ * I τ - γ * I τ) (Ici 0) := by fun_prop
  have hn : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
  have hsub : uIcc 0 t ⊆ Ici (0 : ℝ) := by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self
  have d1 := intervalIntegral.integral_hasDerivAt_right ((h1.mono hsub).intervalIntegrable)
    ((h1.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (h1.continuousAt hn)
  have d2 := intervalIntegral.integral_hasDerivAt_right ((h2.mono hsub).intervalIntegrable)
    ((h2.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (h2.continuousAt hn)
  refine ⟨(d1.const_sub (S 0)).congr_of_eventuallyEq ?_,
    (d2.const_add (I 0)).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hn] with τ hτ using hS τ hτ
  · filter_upwards [hn] with τ hτ using hI τ hτ

/-- The base ICU data of a constant input `β₀ ∈ (0, βmax]`. -/
private theorem const_data (hβ₀ : 0 < β₀) (hβ₀max : β₀ ≤ βmax) :
    ICUConstrainedSIR.IsAdmissible (βmax - β₀) (fun _ => βmax - β₀) ∧ βmax - β₀ < βmax :=
  ⟨⟨measurable_const, fun _ => by linarith, fun _ => le_rfl⟩, by linarith⟩

/-- Conservation of `S + I - (γ / β₀) log S` along a constant input `β₀`. -/
private theorem firstIntegral_const (hβ₀ : 0 < β₀) (hβ₀max : β₀ ≤ βmax)
    (h : IsTrajectory βmax γ (fun _ => β₀) S I) (hS0 : 0 < S 0) {t : ℝ} (ht : 0 ≤ t) :
    firstIntegral (γ / β₀) (S t) (I t) = firstIntegral (γ / β₀) (S 0) (I 0) := by
  have h' : ICUConstrainedSIR.IsSolution βmax γ (fun _ => βmax - β₀) S I := h
  have := h'.firstIntegral_eq_of_const (by linarith) (by linarith) hS0 ht
  rwa [threshold_sub] at this

/-- **The barrier ends on the cap.** Let `γ, β₀ > 0` with `β₀ ≤ βmax`, and let `(S, I)` be a
trajectory of the constant input `β₀` from a state with `S(0) > γ / β₀`, `I(0) > 0` and
`S(0) + I(0) ≤ 1`. It reaches the point `(γ / β₀, I_max)` at a positive time exactly when it
starts on the curve `I = Φ(S)`, `Φ = boundary (γ / β₀) I_max`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Propositions 4.2 and 5.1. -/
theorem IsTrajectory.exists_hit_iff (hγ : 0 < γ) (hβ₀ : 0 < β₀) (hβ₀max : β₀ ≤ βmax)
    (h : IsTrajectory βmax γ (fun _ => β₀) S I) (hS0 : γ / β₀ < S 0) (hI0 : 0 < I 0)
    (hsum : S 0 + I 0 ≤ 1) :
    (∃ t, 0 < t ∧ S t = γ / β₀ ∧ I t = Imax) ↔ I 0 = boundary (γ / β₀) Imax (S 0) := by
  have hσ : 0 < γ / β₀ := div_pos hγ hβ₀
  have hs0 : 0 < S 0 := hσ.trans hS0
  have hV0 := firstIntegral_boundary (iM := Imax) hσ hS0.le
  have hcons := fun t (ht : 0 ≤ t) => firstIntegral_const hβ₀ hβ₀max h hs0 ht
  constructor
  · rintro ⟨t, ht, hSt, hIt⟩
    have := hcons t ht.le
    rw [hSt, hIt] at this
    unfold firstIntegral at this hV0
    linarith
  · intro hI
    obtain ⟨hu, huβ⟩ := const_data hβ₀ hβ₀max
    have h' : ICUConstrainedSIR.IsSolution βmax γ (fun _ => βmax - β₀) S I := h
    obtain ⟨-, sInf, hlim, -, -, -, hlt⟩ :=
      h'.asymptotics hu huβ hγ (mem_triangle_of hs0 hI0 hsum)
    rw [threshold_sub] at hlt
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hlt))
    set T' := max T 0
    obtain ⟨c, hc, hSc⟩ := intermediate_value_Icc' (le_max_right T 0)
      (h'.continuousOn_s.mono Icc_subset_Ici_self) ⟨(hT T' (le_max_left _ _)).le, hS0.le⟩
    have hc0 : 0 < c := by
      rcases hc.1.eq_or_lt with h0 | h0
      · rw [← h0] at hSc; exact absurd hSc hS0.ne'
      · exact h0
    refine ⟨c, hc0, hSc, ?_⟩
    have := hcons c hc.1
    rw [hSc, hI] at this
    unfold firstIntegral at this hV0
    linarith

/-- **The barrier stays strictly below the cap away from the contact time.** Along a
trajectory of the constant input `β₀ ∈ (0, βmax]` (`γ > 0`, `S(0), I(0) > 0`) that passes
through `(γ / β₀, I_max)` at time `t̄ ≥ 0`, `I(t) < I_max` at every other time `t ≥ 0`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Propositions 4.2 and 5.1. -/
theorem IsTrajectory.infected_lt_of_ne (hγ : 0 < γ) (hβ₀ : 0 < β₀) (hβ₀max : β₀ ≤ βmax)
    (h : IsTrajectory βmax γ (fun _ => β₀) S I) (hS0 : 0 < S 0) (hI0 : 0 < I 0) {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hS : S t₁ = γ / β₀) (hI : I t₁ = Imax) {t : ℝ} (ht : 0 ≤ t)
    (hne : t ≠ t₁) : I t < Imax := by
  have hσ : 0 < γ / β₀ := div_pos hγ hβ₀
  obtain ⟨hu, huβ⟩ := const_data hβ₀ hβ₀max
  have h' : ICUConstrainedSIR.IsSolution βmax γ (fun _ => βmax - β₀) S I := h
  have hSt : 0 < S t := h'.s_pos hu hS0 ht
  have hne' : S t ≠ γ / β₀ := by
    rw [← hS]
    exact fun he => hne ((h'.strictAntiOn_s hu huβ hS0 hI0).injOn ht ht₁ he)
  have h1 := firstIntegral_const hβ₀ hβ₀max h hS0 ht
  have h2 := firstIntegral_const hβ₀ hβ₀max h hS0 ht₁
  rw [← h2, hS, hI] at h1
  unfold firstIntegral at h1
  have hlog := log_lt_sub_one_of_pos (div_pos hSt hσ)
    (by rw [Ne, div_eq_one_iff_eq hσ.ne']; exact hne')
  rw [log_div hSt.ne' hσ.ne'] at hlog
  have hmul : γ / β₀ * (log (S t) - log (γ / β₀)) < γ / β₀ * (S t / (γ / β₀) - 1) :=
    mul_lt_mul_of_pos_left hlog hσ
  rw [mul_sub (γ / β₀) (S t / (γ / β₀)), mul_div_cancel₀ (S t) hσ.ne', mul_one] at hmul
  linarith

/-- **Up to the contact time the barrier is the curve `I = Φ(S)`.** Along a trajectory of the
constant input `β₀ ∈ (0, βmax]` (`γ > 0`, `S(0), I(0) > 0`) that passes through
`(γ / β₀, I_max)` at time `t̄ ≥ 0`, `I(t) = Φ(S(t))` with `Φ = boundary (γ / β₀) I_max` for every
`t ∈ [0, t̄]`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Propositions 4.2 and 5.1. -/
theorem IsTrajectory.infected_eq_boundary (hγ : 0 < γ) (hβ₀ : 0 < β₀) (hβ₀max : β₀ ≤ βmax)
    (h : IsTrajectory βmax γ (fun _ => β₀) S I) (hS0 : 0 < S 0) (hI0 : 0 < I 0) {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hS : S t₁ = γ / β₀) (hI : I t₁ = Imax) {t : ℝ} (ht : t ∈ Icc 0 t₁) :
    I t = boundary (γ / β₀) Imax (S t) := by
  have hσ : 0 < γ / β₀ := div_pos hγ hβ₀
  obtain ⟨hu, huβ⟩ := const_data hβ₀ hβ₀max
  have h' : ICUConstrainedSIR.IsSolution βmax γ (fun _ => βmax - β₀) S I := h
  have hle : γ / β₀ ≤ S t := by
    rw [← hS]; exact (h'.strictAntiOn_s hu huβ hS0 hI0).antitoneOn ht.1 ht₁ ht.2
  have hSt : 0 < S t := hσ.trans_le hle
  have h1 := firstIntegral_const hβ₀ hβ₀max h hS0 ht.1
  have h2 := firstIntegral_const hβ₀ hβ₀max h hS0 ht₁
  rw [← h2, hS, hI] at h1
  rw [boundary_of_le hle, log_div hSt.ne' hσ.ne']
  unfold firstIntegral at h1
  linarith

/-- **Tangential contact with the cap.** Along a trajectory of the constant input `β₀ ≠ 0`
that passes through `(γ / β₀, I_max)` at a time `t̄ > 0`, `I'(t̄) = 0`, and the derivative of
`L_f g = β₀ S I - γ I` at `t̄` is `-γ β₀ I_max²`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, proof of Proposition 4.2. -/
theorem IsTrajectory.hasDerivAt_contact (hβ₀ : β₀ ≠ 0)
    (h : IsTrajectory βmax γ (fun _ => β₀) S I) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hS : S t₁ = γ / β₀) (hI : I t₁ = Imax) :
    HasDerivAt I 0 t₁ ∧
      HasDerivAt (fun t => β₀ * S t * I t - γ * I t) (-(γ * β₀ * Imax ^ 2)) t₁ := by
  obtain ⟨dS, dI⟩ := hasDerivAt_of_const h ht₁
  have hz : β₀ * S t₁ * I t₁ - γ * I t₁ = 0 := by
    rw [hS]; field_simp; ring
  refine ⟨dI.congr_deriv hz, ?_⟩
  refine (((dS.const_mul β₀).mul dI).sub (dI.const_mul γ)).congr_deriv ?_
  rw [hz, hS, hI]
  field_simp
  ring

/-- The boundary of a set described as in `frontier_admissibleSet_inter`, read along the
trajectory of the extreme constant input. -/
private theorem mem_frontier_iff_aux {βmax γ β₀ Imax : ℝ} {S I : ℝ → ℝ} {A : Set (ℝ × ℝ)}
    (hA : frontier A ∩ {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1 ∧ x.2 < Imax} =
      {x | (0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1 ∧ x.2 < Imax) ∧ γ / β₀ < x.1 ∧
        x.2 = boundary (γ / β₀) Imax x.1})
    (hγ : 0 < γ) (hβ₀ : 0 < β₀) (hβ₀max : β₀ ≤ βmax)
    (h : IsTrajectory βmax γ (fun _ => β₀) S I)
    (hx : 0 < S 0 ∧ 0 < I 0 ∧ S 0 + I 0 < 1 ∧ I 0 < Imax) :
    (S 0, I 0) ∈ frontier A ↔ γ / β₀ < S 0 ∧ ∃ t, 0 < t ∧ S t = γ / β₀ ∧ I t = Imax := by
  have key : (S 0, I 0) ∈ frontier A ↔ (S 0, I 0) ∈ frontier A ∩
      {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1 ∧ x.2 < Imax} :=
    ⟨fun h' => ⟨h', hx⟩, fun h' => h'.1⟩
  rw [key, hA]
  constructor
  · rintro ⟨-, hs, hi⟩
    exact ⟨hs, (h.exists_hit_iff hγ hβ₀ hβ₀max hs hx.2.1 hx.2.2.1.le).2 hi⟩
  · rintro ⟨hs, hit⟩
    exact ⟨hx, hs, (h.exists_hit_iff hγ hβ₀ hβ₀max hs hx.2.1 hx.2.2.1.le).1 hit⟩

/-- **The barrier of the admissible set is the trajectory of `βmin`.** Let `γ > 0`,
`0 < βmin ≤ βmax`, and let `(S, I)` be a trajectory of the constant input `βmin` from a state with
`0 < S(0)`, `0 < I(0)`, `S(0) + I(0) < 1` and `I(0) < I_max`. That state lies on the boundary of
`𝒜` exactly when `S(0) > γ / βmin` and the trajectory reaches `(γ / βmin, I_max)` at a positive
time.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Proposition 4.2. -/
theorem mem_frontier_admissibleSet_iff {βmin βmax γ Imax : ℝ} {S I : ℝ → ℝ} (hγ : 0 < γ)
    (hβmin : 0 < βmin) (hβ : βmin ≤ βmax) (h : IsTrajectory βmax γ (fun _ => βmin) S I)
    (hx : 0 < S 0 ∧ 0 < I 0 ∧ S 0 + I 0 < 1 ∧ I 0 < Imax) :
    (S 0, I 0) ∈ frontier (admissibleSet βmin βmax γ Imax) ↔
      γ / βmin < S 0 ∧ ∃ t, 0 < t ∧ S t = γ / βmin ∧ I t = Imax :=
  mem_frontier_iff_aux (frontier_admissibleSet_inter hγ hβmin hβ) hγ hβmin hβ h hx

/-- **The barrier of the robust set is the trajectory of `βmax`.** Let `γ > 0`,
`0 < βmin ≤ βmax`, and let `(S, I)` be a trajectory of the constant input `βmax` from a state with
`0 < S(0)`, `0 < I(0)`, `S(0) + I(0) < 1` and `I(0) < I_max`. That state lies on the boundary of
`ℳ` exactly when `S(0) > γ / βmax` and the trajectory reaches `(γ / βmax, I_max)` at a positive
time.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Proposition 5.1. -/
theorem mem_frontier_robustSet_iff {βmin βmax γ Imax : ℝ} {S I : ℝ → ℝ} (hγ : 0 < γ)
    (hβmin : 0 < βmin) (hβ : βmin ≤ βmax) (h : IsTrajectory βmax γ (fun _ => βmax) S I)
    (hx : 0 < S 0 ∧ 0 < I 0 ∧ S 0 + I 0 < 1 ∧ I 0 < Imax) :
    (S 0, I 0) ∈ frontier (robustSet βmin βmax γ Imax) ↔
      γ / βmax < S 0 ∧ ∃ t, 0 < t ∧ S t = γ / βmax ∧ I t = Imax :=
  mem_frontier_iff_aux (frontier_robustSet_inter hγ hβmin hβ) hγ (hβmin.trans_le hβ) le_rfl h hx

end Trajectory

/-! ### Necessary conditions along the barrier -/

section Adjoint

/-- **Ultimate tangentiality for the admissible set.** For `γ > 0`, `0 < βmin ≤ βmax` and
`I_max > 0`, at a point `(z₁, I_max)` of the cap the least value of `L_f g = β z₁ I_max - γ I_max`
over `β ∈ [βmin, βmax]` is `0` exactly when `z₁ = γ / βmin`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Section 4.1, eq. (22) (the condition (17)
of Theorem 3.1). -/
theorem isLeast_capRate_iff {βmin βmax γ Imax z₁ : ℝ} (hγ : 0 < γ) (hβmin : 0 < βmin)
    (hβ : βmin ≤ βmax) (hI : 0 < Imax) :
    IsLeast ((fun β => β * z₁ * Imax - γ * Imax) '' Icc βmin βmax) 0 ↔ z₁ = γ / βmin := by
  constructor
  · rintro ⟨⟨β, ⟨hβ1, hβ2⟩, hβz⟩, hlow⟩
    have hmin := hlow ⟨βmin, ⟨le_rfl, hβ⟩, rfl⟩
    simp only at hβz hmin
    have hβz' : β * z₁ = γ := by
      have : (β * z₁ - γ) * Imax = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hI.ne'
    have hz : 0 < z₁ := by
      by_contra hz; push Not at hz
      nlinarith [hβmin.trans_le hβ1]
    have hmin' : γ ≤ βmin * z₁ := by
      by_contra hc; push Not at hc; nlinarith
    have : βmin * z₁ = γ := le_antisymm (by nlinarith) hmin'
    field_simp; linarith
  · rintro rfl
    refine ⟨⟨βmin, ⟨le_rfl, hβ⟩, by field_simp; ring⟩, ?_⟩
    rintro _ ⟨β, ⟨hβ1, -⟩, rfl⟩
    have : β * (γ / βmin) * Imax - γ * Imax = γ * Imax * (β - βmin) / βmin := by
      field_simp
    dsimp only
    rw [this]
    exact div_nonneg (mul_nonneg (mul_nonneg hγ.le hI.le) (by linarith)) hβmin.le

/-- **Ultimate tangentiality for the robust set.** For `γ > 0`, `0 < βmin ≤ βmax` and `I_max > 0`,
at a point `(z₁, I_max)` of the cap the greatest value of `L_f g = β z₁ I_max - γ I_max` over
`β ∈ [βmin, βmax]` is `0` exactly when `z₁ = γ / βmax`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Section 5.1 (the condition (18) of
Theorem 3.1). -/
theorem isGreatest_capRate_iff {βmin βmax γ Imax z₁ : ℝ} (hγ : 0 < γ) (hβmin : 0 < βmin)
    (hβ : βmin ≤ βmax) (hI : 0 < Imax) :
    IsGreatest ((fun β => β * z₁ * Imax - γ * Imax) '' Icc βmin βmax) 0 ↔ z₁ = γ / βmax := by
  have hβmax : 0 < βmax := hβmin.trans_le hβ
  constructor
  · rintro ⟨⟨β, ⟨hβ1, hβ2⟩, hβz⟩, hup⟩
    have hmax := hup ⟨βmax, ⟨hβ, le_rfl⟩, rfl⟩
    simp only at hβz hmax
    have hβz' : β * z₁ = γ := by
      have : (β * z₁ - γ) * Imax = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hI.ne'
    have hz : 0 < z₁ := by
      by_contra hz; push Not at hz
      nlinarith [hβmin.trans_le hβ1]
    have hmax' : βmax * z₁ ≤ γ := by
      by_contra hc; push Not at hc; nlinarith
    have : βmax * z₁ = γ := le_antisymm hmax' (by nlinarith)
    field_simp; linarith
  · rintro rfl
    refine ⟨⟨βmax, ⟨hβ, le_rfl⟩, by field_simp; ring⟩, ?_⟩
    rintro _ ⟨β, ⟨-, hβ2⟩, rfl⟩
    have : β * (γ / βmax) * Imax - γ * Imax = -(γ * Imax * (βmax - β) / βmax) := by
      field_simp; ring
    dsimp only
    rw [this, neg_nonpos]
    exact div_nonneg (mul_nonneg (mul_nonneg hγ.le hI.le) (by linarith)) hβmax.le

/-- **The adjoint along the barrier.** Along a trajectory of the constant input `β₀ ≠ 0`, at a
time `t > 0` with `S(t) ≠ 0`, `λ = (1 - (γ / β₀) / S, 1)` satisfies the adjoint equation
`λ₁' = β₀ I (λ₁ - λ₂)`, `λ₂' = β₀ S (λ₁ - λ₂) + γ λ₂`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Section 4.1, eq. (23). -/
theorem IsTrajectory.hasDerivAt_adjoint {βmax γ β₀ : ℝ} {S I : ℝ → ℝ} (hβ₀ : β₀ ≠ 0)
    (h : IsTrajectory βmax γ (fun _ => β₀) S I) {t : ℝ} (ht : 0 < t) (hSt : S t ≠ 0) :
    HasDerivAt (fun τ => 1 - γ / β₀ / S τ) (β₀ * I t * ((1 - γ / β₀ / S t) - 1)) t ∧
      HasDerivAt (fun _ => (1 : ℝ)) (β₀ * S t * ((1 - γ / β₀ / S t) - 1) + γ * 1) t := by
  obtain ⟨dS, -⟩ := hasDerivAt_of_const h ht
  refine ⟨((HasDerivAt.div (hasDerivAt_const t (γ / β₀)) dS hSt).const_sub 1).congr_deriv ?_,
    (hasDerivAt_const t (1 : ℝ)).congr_deriv ?_⟩
  · field_simp; ring
  · field_simp; ring

/-- **The adjoint along the barrier is unique.** Let `0 < β₀ ≤ βmax` and let `(S, I)` be a
trajectory of the constant input `β₀` with `S(0) > 0` and `S(t̄) = γ / β₀`. Every solution
`(p₁, p₂)` of the adjoint equation `p₁' = β₀ I (p₁ - p₂)`, `p₂' = β₀ S (p₁ - p₂) + γ p₂` on
`(0, t̄]` with `p(t̄) = (0, 1)` equals `(1 - (γ / β₀) / S, 1)` on `(0, t̄]`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Section 4.1, eq. (23). -/
theorem IsTrajectory.adjoint_unique {βmax γ β₀ : ℝ} {S I p₁ p₂ : ℝ → ℝ} (hβ₀ : 0 < β₀)
    (hβ₀max : β₀ ≤ βmax) (h : IsTrajectory βmax γ (fun _ => β₀) S I) (hS0 : 0 < S 0)
    {t₁ : ℝ}
    (hp : ∀ t ∈ Ioc 0 t₁, HasDerivAt p₁ (β₀ * I t * (p₁ t - p₂ t)) t ∧
      HasDerivAt p₂ (β₀ * S t * (p₁ t - p₂ t) + γ * p₂ t) t)
    (hS : S t₁ = γ / β₀) (h1 : p₁ t₁ = 0) (h2 : p₂ t₁ = 1) :
    ∀ t ∈ Ioc 0 t₁, p₁ t = 1 - γ / β₀ / S t ∧ p₂ t = 1 := by
  intro t ht
  obtain ⟨hu, -⟩ := const_data hβ₀ hβ₀max
  have h' : ICUConstrainedSIR.IsSolution βmax γ (fun _ => βmax - β₀) S I := h
  have hSpos : ∀ τ, 0 ≤ τ → 0 < S τ := fun τ hτ => h'.s_pos hu hS0 hτ
  have hne : γ / β₀ ≠ 0 := hS ▸ (hSpos t₁ (ht.1.le.trans ht.2)).ne'
  set q₁ : ℝ → ℝ := fun τ => p₁ τ - (1 - γ / β₀ / S τ) with hq₁
  set q₂ : ℝ → ℝ := fun τ => p₂ τ - 1 with hq₂
  have hq : ∀ τ ∈ Ioc 0 t₁, HasDerivAt q₁ (β₀ * I τ * (q₁ τ - q₂ τ)) τ ∧
      HasDerivAt q₂ (β₀ * S τ * (q₁ τ - q₂ τ) + γ * q₂ τ) τ := by
    intro τ hτ
    obtain ⟨d1, d2⟩ := hp τ hτ
    obtain ⟨e1, e2⟩ := h.hasDerivAt_adjoint hβ₀.ne' hτ.1 (hSpos τ hτ.1.le).ne'
    exact ⟨(d1.sub e1).congr_deriv (by simp only [hq₁, hq₂]; ring),
      (d2.sub e2).congr_deriv (by simp only [hq₁, hq₂]; ring)⟩
  obtain ⟨hcS, hcI, -, -⟩ := isTrajectory_iff.1 h
  have hsub : Icc t t₁ ⊆ Ici 0 := fun x hx => ht.1.le.trans hx.1
  obtain ⟨BS, hBS⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcS.mono hsub)
  obtain ⟨BI, hBI⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcI.mono hsub)
  set K := 2 * |β₀| * (|BS| + |BI|) + |γ| with hK
  set f : ℝ → ℝ × ℝ := fun τ => (q₁ (t₁ - τ), q₂ (t₁ - τ)) with hf
  set f' : ℝ → ℝ × ℝ := fun τ => (-(β₀ * I (t₁ - τ) * (q₁ (t₁ - τ) - q₂ (t₁ - τ))),
    -(β₀ * S (t₁ - τ) * (q₁ (t₁ - τ) - q₂ (t₁ - τ)) + γ * q₂ (t₁ - τ))) with hf'
  have hmem : ∀ x ∈ Icc 0 (t₁ - t), t₁ - x ∈ Ioc 0 t₁ := fun x hx =>
    ⟨by linarith [hx.2, ht.1], by linarith [hx.1]⟩
  have hderiv : ∀ x ∈ Icc 0 (t₁ - t), HasDerivAt f (f' x) x := fun x hx =>
    HasDerivAt.prodMk (HasDerivAt.comp_const_sub t₁ x (hq _ (hmem x hx)).1)
      (HasDerivAt.comp_const_sub t₁ x (hq _ (hmem x hx)).2)
  have key := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := f) (f' := f') (K := K)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hderiv x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by simp [hf, hq₁, hq₂, hS, h1, h2, div_self hne])
    (fun x hx => by
      have hu : t₁ - x ∈ Icc t t₁ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hS' : |S (t₁ - x)| ≤ |BS| := by
        have := hBS _ hu; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
      have hI' : |I (t₁ - x)| ≤ |BI| := by
        have := hBI _ hu; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
      have hn : ‖f x‖ = max |q₁ (t₁ - x)| |q₂ (t₁ - x)| := by
        simp only [hf, Prod.norm_def, Real.norm_eq_abs]
      have hn' : ‖f' x‖ = max |β₀ * I (t₁ - x) * (q₁ (t₁ - x) - q₂ (t₁ - x))|
          |β₀ * S (t₁ - x) * (q₁ (t₁ - x) - q₂ (t₁ - x)) + γ * q₂ (t₁ - x)| := by
        simp only [hf', Prod.norm_def, Real.norm_eq_abs, abs_neg]
      have hm1 : |q₁ (t₁ - x)| ≤ ‖f x‖ := hn ▸ le_max_left _ _
      have hm2 : |q₂ (t₁ - x)| ≤ ‖f x‖ := hn ▸ le_max_right _ _
      have hd : |q₁ (t₁ - x) - q₂ (t₁ - x)| ≤ 2 * ‖f x‖ := (abs_sub _ _).trans (by linarith)
      have h0 : 0 ≤ ‖f x‖ := norm_nonneg _
      rw [hn']
      refine max_le ?_ ?_
      · rw [abs_mul, abs_mul]
        calc |β₀| * |I (t₁ - x)| * |q₁ (t₁ - x) - q₂ (t₁ - x)|
            ≤ |β₀| * |BI| * (2 * ‖f x‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hI' (abs_nonneg _)) hd (abs_nonneg _)
                (by positivity)
          _ ≤ K * ‖f x‖ := by
              have : 0 ≤ (2 * |β₀| * |BS| + |γ|) * ‖f x‖ := by positivity
              rw [hK]; linarith
      · calc _ ≤ |β₀ * S (t₁ - x) * (q₁ (t₁ - x) - q₂ (t₁ - x))| + |γ * q₂ (t₁ - x)| :=
              abs_add_le _ _
          _ ≤ |β₀| * |BS| * (2 * ‖f x‖) + |γ| * ‖f x‖ := by
              rw [abs_mul, abs_mul, abs_mul]
              exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hS' (abs_nonneg _)) hd
                (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left hm2 (abs_nonneg _))
          _ ≤ K * ‖f x‖ := by
              have : 0 ≤ (2 * |β₀| * |BI|) * ‖f x‖ := by positivity
              rw [hK]; linarith)
  have := key (t₁ - t) ⟨by linarith [ht.2], le_rfl⟩
  simp only [hf, sub_sub_cancel, Prod.mk_eq_zero, hq₁, hq₂] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- **The switching function is positive along the barrier.** Along a trajectory of the constant
input `β₀ ∈ (0, βmax]` with `γ > 0` and `S(0) > 0`, the switching function `λ₂ - λ₁` of
`λ = (1 - (γ / β₀) / S, 1)` is positive at every `t ≥ 0`; for this sign the rule (25) selects `βmin`
and the rule (34) selects `βmax`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, eqs. (25) and (34), Propositions 4.1
and 5.1. -/
theorem IsTrajectory.switching_pos {βmax γ β₀ : ℝ} {S I : ℝ → ℝ} (hγ : 0 < γ) (hβ₀ : 0 < β₀)
    (hβ₀max : β₀ ≤ βmax) (h : IsTrajectory βmax γ (fun _ => β₀) S I) (hS0 : 0 < S 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 < 1 - (1 - γ / β₀ / S t) := by
  obtain ⟨hu, -⟩ := const_data hβ₀ hβ₀max
  have h' : ICUConstrainedSIR.IsSolution βmax γ (fun _ => βmax - β₀) S I := h
  rw [sub_sub_cancel]
  exact div_pos (div_pos hγ hβ₀) (h'.s_pos hu hS0 ht)

/-- **The Hamiltonian is minimized by `βmin`.** For `γ > 0`, `0 < βmin ≤ βmax`, `s > 0` and `i ≥ 0`,
with `λ = (1 - (γ / βmin) / s, 1)` the Hamiltonian `λᵀ f(x, β) = λ₁ (-β s i) + λ₂ (β s i - γ i)` has
least value `0` over `β ∈ [βmin, βmax]`, and it vanishes at `β = βmin`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Section 4.1, eq. (24) (the condition (15)
of Theorem 3.1). -/
theorem isLeast_hamiltonian {βmin βmax γ s i : ℝ} (hγ : 0 < γ) (hβmin : 0 < βmin)
    (hβ : βmin ≤ βmax) (hs : 0 < s) (hi : 0 ≤ i) :
    IsLeast ((fun β => (1 - γ / βmin / s) * (-(β * s * i)) + 1 * (β * s * i - γ * i)) ''
      Icc βmin βmax) 0 ∧
      (1 - γ / βmin / s) * (-(βmin * s * i)) + 1 * (βmin * s * i - γ * i) = 0 := by
  have h0 : (1 - γ / βmin / s) * (-(βmin * s * i)) + 1 * (βmin * s * i - γ * i) = 0 := by
    field_simp; ring
  refine ⟨⟨⟨βmin, ⟨le_rfl, hβ⟩, h0⟩, ?_⟩, h0⟩
  rintro _ ⟨β, ⟨hβ1, -⟩, rfl⟩
  have : (1 - γ / βmin / s) * (-(β * s * i)) + 1 * (β * s * i - γ * i) =
      γ * i * (β - βmin) / βmin := by
    field_simp; ring
  dsimp only
  rw [this]
  exact div_nonneg (mul_nonneg (mul_nonneg hγ.le hi) (by linarith)) hβmin.le

/-- **The Hamiltonian is maximized by `βmax`.** For `γ > 0`, `0 < βmin ≤ βmax`, `s > 0` and `i ≥ 0`,
with `λ = (1 - (γ / βmax) / s, 1)` the Hamiltonian `λᵀ f(x, β) = λ₁ (-β s i) + λ₂ (β s i - γ i)` has
greatest value `0` over `β ∈ [βmin, βmax]`, and it vanishes at `β = βmax`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Section 5.1 (the condition (16) of
Theorem 3.1). -/
theorem isGreatest_hamiltonian {βmin βmax γ s i : ℝ} (hγ : 0 < γ) (hβmin : 0 < βmin)
    (hβ : βmin ≤ βmax) (hs : 0 < s) (hi : 0 ≤ i) :
    IsGreatest ((fun β => (1 - γ / βmax / s) * (-(β * s * i)) + 1 * (β * s * i - γ * i)) ''
      Icc βmin βmax) 0 ∧
      (1 - γ / βmax / s) * (-(βmax * s * i)) + 1 * (βmax * s * i - γ * i) = 0 := by
  have hβmax : 0 < βmax := hβmin.trans_le hβ
  have h0 : (1 - γ / βmax / s) * (-(βmax * s * i)) + 1 * (βmax * s * i - γ * i) = 0 := by
    field_simp; ring
  refine ⟨⟨⟨βmax, ⟨hβ, le_rfl⟩, h0⟩, ?_⟩, h0⟩
  rintro _ ⟨β, ⟨-, hβ2⟩, rfl⟩
  have : (1 - γ / βmax / s) * (-(β * s * i)) + 1 * (β * s * i - γ * i) =
      -(γ * i * (βmax - β) / βmax) := by
    field_simp; ring
  dsimp only
  rw [this, neg_nonpos]
  exact div_nonneg (mul_nonneg (mul_nonneg hγ.le hi) (by linarith)) hβmax.le

/-- A function vanishing on an open set has derivative `0` there. -/
private theorem deriv_eq_zero_of_eqOn {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hf : ∀ t ∈ J, f t = 0) {t f' : ℝ} (ht : t ∈ J) (hd : HasDerivAt f f' t) : f' = 0 :=
  hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (by filter_upwards [hJ.mem_nhds ht] with τ hτ using hf τ hτ))

/-- **No singular arcs (SIR).** Let `γ ≠ 0`, let `b, S, I` be any functions and let `(p₁, p₂)`
solve the adjoint equation `p₁' = b I (p₁ - p₂)`, `p₂' = b S (p₁ - p₂) + γ p₂` on an open set
`J`. If the switching function `p₂ - p₁` vanishes on `J`, then `p₁ = p₂ = 0` on `J`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Proposition 4.1 and Section 5.1. -/
theorem eq_zero_of_switching_eq_zero {γ : ℝ} (hγ : γ ≠ 0) {b S I p₁ p₂ : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J)
    (hp : ∀ t ∈ J, HasDerivAt p₁ (b t * I t * (p₁ t - p₂ t)) t ∧
      HasDerivAt p₂ (b t * S t * (p₁ t - p₂ t) + γ * p₂ t) t)
    (hsw : ∀ t ∈ J, p₂ t - p₁ t = 0) : ∀ t ∈ J, p₁ t = 0 ∧ p₂ t = 0 := by
  intro t ht
  obtain ⟨h1, h2⟩ := hp t ht
  have hz := deriv_eq_zero_of_eqOn hJ hsw ht (h2.sub h1)
  have heq : p₁ t = p₂ t := by linarith [hsw t ht]
  rw [heq, sub_self, mul_zero, mul_zero, zero_add, sub_zero] at hz
  have h2z : p₂ t = 0 := (mul_eq_zero.1 hz).resolve_left hγ
  exact ⟨heq.trans h2z, h2z⟩

end Adjoint

/-! ### The SEIR model with distancing and isolation -/

section SEIR

/-- **Ultimate tangentiality for the SEIR admissible set.** For `η > 0`, `γmin ≤ γmax` and
`I_max > 0`, at a point `(z₁, z₂, I_max)` of the cap of the SEIR model
`S' = -β S I`, `E' = β S I - η E`, `I' = η E - γ I`, the least value of `L_f g = η z₂ - γ I_max`
over `γ ∈ [γmin, γmax]` is `0` exactly when `z₂ = γmax I_max / η`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Section 4.2, eq. (30). -/
theorem seir_isLeast_capRate_iff {η γmin γmax Imax z₂ : ℝ} (hη : 0 < η) (hγ : γmin ≤ γmax)
    (hI : 0 < Imax) :
    IsLeast ((fun g => η * z₂ - g * Imax) '' Icc γmin γmax) 0 ↔ z₂ = γmax * Imax / η := by
  constructor
  · rintro ⟨⟨g, ⟨hg1, hg2⟩, hgz⟩, hlow⟩
    have hmin := hlow ⟨γmax, ⟨hγ, le_rfl⟩, rfl⟩
    simp only at hgz hmin
    have : η * z₂ = γmax * Imax := by nlinarith
    field_simp; linarith
  · rintro rfl
    refine ⟨⟨γmax, ⟨hγ, le_rfl⟩, by field_simp; ring⟩, ?_⟩
    rintro _ ⟨g, ⟨-, hg2⟩, rfl⟩
    dsimp only
    rw [mul_div_cancel₀ _ hη.ne']
    nlinarith

/-- **Ultimate tangentiality for the SEIR robust set.** For `η > 0`, `γmin ≤ γmax` and
`I_max > 0`, at a point `(z₁, z₂, I_max)` of the cap of the SEIR model, the greatest value of
`L_f g = η z₂ - γ I_max` over `γ ∈ [γmin, γmax]` is `0` exactly when `z₂ = γmin I_max / η`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Section 5.2, eq. (35). -/
theorem seir_isGreatest_capRate_iff {η γmin γmax Imax z₂ : ℝ} (hη : 0 < η) (hγ : γmin ≤ γmax)
    (hI : 0 < Imax) :
    IsGreatest ((fun g => η * z₂ - g * Imax) '' Icc γmin γmax) 0 ↔ z₂ = γmin * Imax / η := by
  constructor
  · rintro ⟨⟨g, ⟨hg1, hg2⟩, hgz⟩, hup⟩
    have hmax := hup ⟨γmin, ⟨le_rfl, hγ⟩, rfl⟩
    simp only at hgz hmax
    have : η * z₂ = γmin * Imax := by nlinarith
    field_simp; linarith
  · rintro rfl
    refine ⟨⟨γmin, ⟨le_rfl, hγ⟩, by field_simp; ring⟩, ?_⟩
    rintro _ ⟨g, ⟨hg1, -⟩, rfl⟩
    dsimp only
    rw [mul_div_cancel₀ _ hη.ne']
    nlinarith

/-- **No singular arcs in the contact rate (SEIR).** Let `η ≠ 0`, let `b, g, S, I` be functions with
`g ≠ 0` on an open set `J`, and let `(p₁, p₂, p₃)` solve the SEIR adjoint equation
`p₁' = b I (p₁ - p₂)`, `p₂' = η (p₂ - p₃)`, `p₃' = b S (p₁ - p₂) + g p₃` on `J`, with contact rate
`b` and removal rate `g`. If `p₂ - p₁` vanishes on `J`, then `p₁ = p₂ = p₃ = 0` on `J`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Proposition 4.3 (first part of its
proof). -/
theorem seir_eq_zero_of_switching_eq_zero {η : ℝ} (hη : η ≠ 0) {b g S I p₁ p₂ p₃ : ℝ → ℝ}
    {J : Set ℝ} (hJ : IsOpen J) (hg : ∀ t ∈ J, g t ≠ 0)
    (hp : ∀ t ∈ J, HasDerivAt p₁ (b t * I t * (p₁ t - p₂ t)) t ∧
      HasDerivAt p₂ (η * (p₂ t - p₃ t)) t ∧
      HasDerivAt p₃ (b t * S t * (p₁ t - p₂ t) + g t * p₃ t) t)
    (hsw : ∀ t ∈ J, p₂ t - p₁ t = 0) : ∀ t ∈ J, p₁ t = 0 ∧ p₂ t = 0 ∧ p₃ t = 0 := by
  have h23 : ∀ t ∈ J, p₂ t - p₃ t = 0 := by
    intro t ht
    obtain ⟨h1, h2, -⟩ := hp t ht
    have hz := deriv_eq_zero_of_eqOn hJ hsw ht (h2.sub h1)
    have heq : p₁ t - p₂ t = 0 := by linarith [hsw t ht]
    rw [heq, mul_zero, sub_zero] at hz
    exact (mul_eq_zero.1 hz).resolve_left hη
  intro t ht
  obtain ⟨-, h2, h3⟩ := hp t ht
  have hz := deriv_eq_zero_of_eqOn hJ h23 ht (h2.sub h3)
  have heq : p₁ t - p₂ t = 0 := by linarith [hsw t ht]
  rw [heq, h23 t ht, mul_zero, mul_zero, zero_add, zero_sub, neg_eq_zero] at hz
  have h3z : p₃ t = 0 := (mul_eq_zero.1 hz).resolve_left (hg t ht)
  have h2z : p₂ t = 0 := by linarith [h23 t ht]
  exact ⟨by linarith [hsw t ht], h2z, h3z⟩

/-- **No singular arcs in the removal rate (SEIR).** Let `η ≠ 0` and let `(p₁, p₂, p₃)` solve the
SEIR adjoint equation `p₁' = b I (p₁ - p₂)`, `p₂' = η (p₂ - p₃)`, `p₃' = b S (p₁ - p₂) + g p₃` on an
open set `J` where `g`, `b` and `S` do not vanish. If `p₃` vanishes on `J`, then `p₁ = p₂ = p₃ = 0`
on `J`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Proposition 4.3 (second part of its
proof). -/
theorem seir_eq_zero_of_removalSwitching_eq_zero {η : ℝ} (hη : η ≠ 0)
    {b g S I p₁ p₂ p₃ : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hg : ∀ t ∈ J, g t ≠ 0)
    (hb : ∀ t ∈ J, b t ≠ 0) (hS : ∀ t ∈ J, S t ≠ 0)
    (hp : ∀ t ∈ J, HasDerivAt p₁ (b t * I t * (p₁ t - p₂ t)) t ∧
      HasDerivAt p₂ (η * (p₂ t - p₃ t)) t ∧
      HasDerivAt p₃ (b t * S t * (p₁ t - p₂ t) + g t * p₃ t) t)
    (hsw : ∀ t ∈ J, p₃ t = 0) : ∀ t ∈ J, p₁ t = 0 ∧ p₂ t = 0 ∧ p₃ t = 0 := by
  refine seir_eq_zero_of_switching_eq_zero hη hJ hg hp fun t ht => ?_
  obtain ⟨-, -, h3⟩ := hp t ht
  have hz := deriv_eq_zero_of_eqOn hJ hsw ht h3
  rw [hsw t ht, mul_zero, add_zero] at hz
  rcases mul_eq_zero.1 hz with h | h
  · exact absurd h (mul_ne_zero (hb t ht) (hS t ht))
  · linarith

/-- **The SEIR barrier lies below the cap just before contact.** Let `η, I_max, ε > 0` and let `E`,
`I` satisfy `E' = β₀ S I - η E` and `I' = η E - γ₀ I` on `(t̄ - ε, t̄ + ε)` (constant inputs `β₀`,
`γ₀`), with `I(t̄) = I_max`, `E(t̄) = γ₀ I_max / η` and `β₀ S(t̄) < γ₀`. Then `I'(t̄) = 0`, the
derivative of `η E - γ₀ I` at `t̄` is `η I_max (β₀ S(t̄) - γ₀)`, and `I < I_max` on a left
neighbourhood of `t̄`. The source takes `(β₀, γ₀) = (βmin, γmax)` for `𝒜` and `(βmax, γmin)` for
`ℳ`.

Source: Esterhuizen, Lévine and Streif, arXiv:2109.05754, Propositions 4.4 and 5.2. -/
theorem seir_contact {η β₀ γ₀ Imax t₁ ε : ℝ} {S E I : ℝ → ℝ} (hη : 0 < η) (hI : 0 < Imax)
    (hε : 0 < ε)
    (hE : ∀ t ∈ Ioo (t₁ - ε) (t₁ + ε), HasDerivAt E (β₀ * S t * I t - η * E t) t)
    (hId : ∀ t ∈ Ioo (t₁ - ε) (t₁ + ε), HasDerivAt I (η * E t - γ₀ * I t) t)
    (hIt : I t₁ = Imax) (hEt : E t₁ = γ₀ * Imax / η) (hz : β₀ * S t₁ < γ₀) :
    HasDerivAt I 0 t₁ ∧
      HasDerivAt (fun t => η * E t - γ₀ * I t) (η * Imax * (β₀ * S t₁ - γ₀)) t₁ ∧
      ∀ᶠ t in 𝓝[<] t₁, I t < Imax := by
  have hmem : t₁ ∈ Ioo (t₁ - ε) (t₁ + ε) := ⟨by linarith, by linarith⟩
  have hL0 : η * E t₁ - γ₀ * I t₁ = 0 := by
    rw [hEt, hIt]; field_simp; ring
  have hdL : HasDerivAt (fun t => η * E t - γ₀ * I t) (η * Imax * (β₀ * S t₁ - γ₀)) t₁ := by
    refine (((hE t₁ hmem).const_mul η).sub ((hId t₁ hmem).const_mul γ₀)).congr_deriv ?_
    rw [hL0, hIt, hEt]; field_simp; ring
  refine ⟨(hId t₁ hmem).congr_deriv hL0, hdL, ?_⟩
  have hneg : η * Imax * (β₀ * S t₁ - γ₀) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hη hI) (by linarith)
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg
    (f := fun t => η * E t - γ₀ * I t) (x₀ := t₁) (by rw [hdL.deriv]; exact hneg) hL0
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
    (hsign.and (Ioo_mem_nhds hmem.1 hmem.2)).exists_Ioo_subset
  filter_upwards [Ioo_mem_nhdsLT hl] with t ht
  have hcont : ContinuousOn I (Icc t t₁) := fun x hx =>
    (hId x (hsub ⟨ht.1.trans_le hx.1, hx.2.trans_lt hu⟩).2).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope I (fun x => η * E x - γ₀ * I x) ht.2 hcont
    fun x hx => hId x (hsub ⟨ht.1.trans hx.1, hx.2.trans hu⟩).2
  have hpos : 0 < η * E c - γ₀ * I c := by
    have := (hsub ⟨ht.1.trans hc.1, hc.2.trans hu⟩).1
    rw [sign_pos (sub_pos.2 hc.2)] at this
    exact sign_eq_one_iff.1 this
  rw [hslope] at hpos
  have := (div_pos_iff_of_pos_right (sub_pos.2 ht.2)).1 hpos
  linarith

end SEIR

end Domains.Biology.Epidemiology.SIRInfectionCapBarrier
