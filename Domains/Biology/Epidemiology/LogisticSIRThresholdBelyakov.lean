/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Threshold and Belyakov transition of the logistic SIR model without vaccination

For positive parameters `A, β, μ, d, g` with `σ = μ + d`, the SIR system with
logistically growing susceptibles and no vaccination, reduced to the `(S, I)` plane, is
`Ṡ = S (A - S) - β I S` and `İ = β I S - (σ + g) I`, with basic reproduction number
`R₀ = A β / (σ + g)`. Its equilibria are `E₀ = (0, 0)`, `E₁ = (A, 0)` and
`E₂ = (A / R₀, A / β (1 - 1 / R₀))`, and `E₂` lies in the open first quadrant exactly
when `R₀ > 1`.

Carvalho and Rodrigues (Section 5, Lemma 2) show: `E₀` is a saddle for every `R₀ > 0`;
`E₁` is a sink if `R₀ < 1` and a saddle if `R₀ > 1`, undergoing a transcritical
bifurcation with `E₂` at `R₀ = 1`; and `E₂` is a stable node if
`1 < R₀ < 1 + 1 / (4 β)` and a stable focus if `R₀ > 1 + 1 / (4 β)`, undergoing a
Belyakov transition (eigenvalues passing from real to complex) at
`R₀ = 1 + 1 / (4 β)`. Hence the transcritical bifurcation at `R₀ = 1` is the threshold
for endemicity: for `R₀ < 1` the disease-free state `E₁` is the only stable equilibrium,
while for `R₀ > 1` the endemic equilibrium `E₂` is the stable one.

The linear stability vocabulary is `MathlibExt.Biology.Dynamics.PlanarStability`:
"sink" (both eigenvalues with negative real part) is `IsLinearlyStable`, while "saddle",
"stable node" and "stable focus" are the corresponding `linearType` classes of the
Jacobian. The transcritical bifurcation is recorded as the collision `E₂ = E₁` at
`R₀ = 1` together with the exchange of stability on either side; the Belyakov transition
as the vanishing of the discriminant `τ² = 4 Δ` of the Jacobian at `E₂` at the threshold,
with real spectrum below (the node regime) and nonreal spectrum above (the focus regime).

Sources: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "SIR model with vaccination:
bifurcation analysis", arXiv:2211.16339 (2022), Section 5 (the case without vaccination),
Lemma 2, https://doi.org/10.48550/arXiv.2211.16339. Published version: Qualitative Theory
of Dynamical Systems 22(3) (2023), article 105,
https://doi.org/10.1007/s12346-023-00802-2; locators above refer to the arXiv version.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.LogisticSIRThresholdBelyakovWanted

open MathlibExt.Biology.Dynamics.PlanarStability

/-- Parameters `A, β, μ, d, g > 0` of the logistic SIR model without vaccination: the carrying
capacity `A` of the susceptibles, the transmission rate `β`, the natural death rate `μ`, the
disease-induced death rate `d` and the recovery rate `g` (Carvalho–Rodrigues hypothesis (C1)). -/
structure Params where
  /-- Carrying capacity of susceptibles in the absence of disease. -/
  A : ℝ
  /-- Transmission rate. -/
  β : ℝ
  /-- Natural death rate. -/
  μ : ℝ
  /-- Disease-induced death rate. -/
  d : ℝ
  /-- Recovery rate. -/
  g : ℝ
  /-- The carrying capacity is positive. -/
  A_pos : 0 < A
  /-- The transmission rate is positive. -/
  β_pos : 0 < β
  /-- The natural death rate is positive. -/
  μ_pos : 0 < μ
  /-- The disease-induced death rate is positive. -/
  d_pos : 0 < d
  /-- The recovery rate is positive. -/
  g_pos : 0 < g

namespace Params

/-- Total death rate `σ = μ + d`. -/
def sigma (p : Params) : ℝ := p.μ + p.d

/-- Basic reproduction number `R₀ = A β / (σ + g)`. -/
noncomputable def R₀ (p : Params) : ℝ := p.A * p.β / (p.sigma + p.g)

/-- Vector field of the system on the `(S, I)` plane:
`(S (A - S) - β I S, β I S - (σ + g) I)`. -/
def field (p : Params) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (p.A - z.1) - p.β * z.2 * z.1, p.β * z.2 * z.1 - (p.sigma + p.g) * z.2)

/-- The trivial equilibrium `E₀ = (0, 0)`. -/
def trivialEq (_ : Params) : ℝ × ℝ := (0, 0)

/-- The disease-free equilibrium `E₁ = (A, 0)`. -/
def diseaseFreeEq (p : Params) : ℝ × ℝ := (p.A, 0)

/-- The endemic equilibrium `E₂ = (A / R₀, A / β (1 - 1 / R₀))`. -/
noncomputable def endemicEq (p : Params) : ℝ × ℝ :=
  (p.A / p.R₀, p.A / p.β * (1 - 1 / p.R₀))

/-- Jacobian of the vector field at `(S, I)`:
`[[A - 2 S - β I, -β S], [β I, β S - (σ + g)]]`. -/
def jacobian (p : Params) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.A - 2 * z.1 - p.β * z.2, -p.β * z.1;
     p.β * z.2, p.β * z.1 - (p.sigma + p.g)]

private theorem endemic_coordinates (p : Params) :
    p.endemicEq = ((p.sigma + p.g) / p.β,
      (p.A - (p.sigma + p.g) / p.β) / p.β) := by
  have hq : 0 < p.sigma + p.g := by
    dsimp [sigma]
    linarith [p.μ_pos, p.d_pos, p.g_pos]
  apply Prod.ext <;> dsimp [endemicEq, R₀] <;>
    field_simp [ne_of_gt p.A_pos, ne_of_gt p.β_pos, ne_of_gt hq]

/-- **Threshold and Belyakov transition of the logistic SIR model without vaccination.**
For positive parameters, with `σ = μ + d` and `R₀ = A β / (σ + g)`: `E₀`, `E₁` and `E₂`
are the equilibria of the `(S, I)` system (each annihilates `field`, and every zero of
`field` is one of them); `E₂` lies in the open first quadrant exactly when `R₀ > 1`.
`E₀` is a saddle for every `R₀ > 0`. `E₁` is a sink (`IsLinearlyStable`) if `R₀ < 1`
and a saddle if `R₀ > 1`, and coincides with `E₂` at `R₀ = 1` (transcritical
bifurcation). `E₂` is a stable node if `1 < R₀ < 1 + 1 / (4 β)` and a stable focus if
`R₀ > 1 + 1 / (4 β)`; at `R₀ = 1 + 1 / (4 β)` its Jacobian has vanishing discriminant
`τ² = 4 Δ` (Belyakov transition, eigenvalues passing from real to complex). Consequently
the transcritical bifurcation at `R₀ = 1` is the threshold for endemicity: for `R₀ < 1`
the disease-free equilibrium `E₁` is the only linearly stable equilibrium, while for
`R₀ > 1` the endemic equilibrium `E₂` is the stable one.

"Saddle", "stable node" and "stable focus" are the `linearType` classes of the Jacobian;
"sink" (both eigenvalues with negative real part) is `IsLinearlyStable`.

Source: Carvalho and Rodrigues, Section 5, Lemma 2. -/
public theorem threshold_belyakov (p : Params) :
    p.field p.trivialEq = 0
      ∧ p.field p.diseaseFreeEq = 0
      ∧ p.field p.endemicEq = 0
      ∧ (∀ z : ℝ × ℝ, p.field z = 0 →
          z = p.trivialEq ∨ z = p.diseaseFreeEq ∨ z = p.endemicEq)
      ∧ ((0 < p.endemicEq.1 ∧ 0 < p.endemicEq.2) ↔ 1 < p.R₀)
      ∧ (0 < p.R₀ →
        linearType (p.jacobian p.trivialEq).trace (p.jacobian p.trivialEq).det = .saddle)
      ∧ (p.R₀ < 1 →
        IsLinearlyStable (p.jacobian p.diseaseFreeEq).trace
          (p.jacobian p.diseaseFreeEq).det)
      ∧ (1 < p.R₀ →
        linearType (p.jacobian p.diseaseFreeEq).trace (p.jacobian p.diseaseFreeEq).det
          = .saddle)
      ∧ (p.R₀ = 1 → p.endemicEq = p.diseaseFreeEq)
      ∧ ((1 < p.R₀ ∧ p.R₀ < 1 + 1 / (4 * p.β)) →
        linearType (p.jacobian p.endemicEq).trace (p.jacobian p.endemicEq).det
          = .stableNode)
      ∧ (1 + 1 / (4 * p.β) < p.R₀ →
        linearType (p.jacobian p.endemicEq).trace (p.jacobian p.endemicEq).det
          = .stableFocus)
      ∧ (p.R₀ = 1 + 1 / (4 * p.β) →
        (p.jacobian p.endemicEq).trace ^ 2 = 4 * (p.jacobian p.endemicEq).det)
      ∧ (p.R₀ < 1 →
        IsLinearlyStable (p.jacobian p.diseaseFreeEq).trace
            (p.jacobian p.diseaseFreeEq).det
          ∧ ¬ IsLinearlyStable (p.jacobian p.trivialEq).trace
            (p.jacobian p.trivialEq).det
          ∧ ¬ IsLinearlyStable (p.jacobian p.endemicEq).trace
            (p.jacobian p.endemicEq).det)
      ∧ (1 < p.R₀ →
        IsLinearlyStable (p.jacobian p.endemicEq).trace (p.jacobian p.endemicEq).det
          ∧ ¬ IsLinearlyStable (p.jacobian p.trivialEq).trace
            (p.jacobian p.trivialEq).det
          ∧ ¬ IsLinearlyStable (p.jacobian p.diseaseFreeEq).trace
            (p.jacobian p.diseaseFreeEq).det)
    := by
  have hq : 0 < p.sigma + p.g := by
    dsimp [sigma]
    linarith [p.μ_pos, p.d_pos, p.g_pos]
  let q := p.sigma + p.g
  let s := q / p.β
  have hs : 0 < s := div_pos hq p.β_pos
  have hcut : 0 < 4 * p.β := by linarith only [p.β_pos]
  have hsplit : (1 + 1 / (4 * p.β)) * s = s + s / (4 * p.β) := by ring
  have hb : p.β ≠ 0 := ne_of_gt p.β_pos
  have hsβ : p.β * s = q := by
    dsimp [s]
    field_simp
  have he : p.endemicEq = (s, (p.A - s) / p.β) := endemic_coordinates p
  have hR : p.R₀ = p.A / s := by
    dsimp [R₀, s, q]
    field_simp [hb, ne_of_gt hq]
  have hlt : 1 < p.R₀ ↔ s < p.A := by
    rw [hR, lt_div_iff₀ hs, one_mul]
  have hgt : p.R₀ < 1 ↔ p.A < s := by
    rw [hR, div_lt_iff₀ hs, one_mul]
  have hd0 : (p.jacobian p.trivialEq).det = -p.A * q := by
    simp [jacobian, trivialEq, Matrix.det_fin_two, q]
    ring
  have ht1 : (p.jacobian p.diseaseFreeEq).trace = -p.A + (p.A * p.β - q) := by
    simp [jacobian, diseaseFreeEq, Matrix.trace_fin_two, q]
    ring
  have hd1 : (p.jacobian p.diseaseFreeEq).det = -p.A * (p.A * p.β - q) := by
    simp [jacobian, diseaseFreeEq, Matrix.det_fin_two, q]
    ring
  have hbi : p.β * ((p.A - s) / p.β) = p.A - s := by
    field_simp
  have ht2 : (p.jacobian p.endemicEq).trace = -s := by
    rw [he]
    simp [jacobian, Matrix.trace_fin_two, hbi, hsβ]
    ring
  have hd2 : (p.jacobian p.endemicEq).det = q * (p.A - s) := by
    rw [he]
    simp [jacobian, Matrix.det_fin_two, hbi, hsβ, q]
    ring
  have hdisc : (p.jacobian p.endemicEq).trace ^ 2 -
      4 * (p.jacobian p.endemicEq).det = s * (s - 4 * p.β * (p.A - s)) := by
    rw [ht2, hd2, ← hsβ]
    ring
  have hnot0 : ¬ IsLinearlyStable (p.jacobian p.trivialEq).trace
      (p.jacobian p.trivialEq).det := by
    rw [isLinearlyStable_iff, hd0]
    intro h
    have := mul_pos p.A_pos hq
    linarith [h.2]
  have hstable1 : p.R₀ < 1 → IsLinearlyStable (p.jacobian p.diseaseFreeEq).trace
      (p.jacobian p.diseaseFreeEq).det := by
    intro h
    have hsmall : p.A * p.β < q := by
      dsimp [R₀] at h
      exact (div_lt_iff₀ hq).1 h |>.trans_eq (one_mul q)
    rw [isLinearlyStable_iff, ht1, hd1]
    exact ⟨by linarith [p.A_pos], mul_pos_of_neg_of_neg (by linarith [p.A_pos])
      (by linarith)⟩
  have hsaddle1 : 1 < p.R₀ → linearType (p.jacobian p.diseaseFreeEq).trace
      (p.jacobian p.diseaseFreeEq).det = .saddle := by
    intro h
    have hlarge : q < p.A * p.β := by
      dsimp [R₀] at h
      simpa only [one_mul] using (lt_div_iff₀ hq).1 h
    rw [linearType_eq_saddle_iff, hd1]
    exact mul_neg_of_neg_of_pos (by linarith [p.A_pos]) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hstable1, hsaddle1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [field, trivialEq]
  · simp [field, diseaseFreeEq]
  · rw [he]
    apply Prod.ext <;> simp [field, hbi] <;> ring
  · rintro ⟨S, I⟩ hz
    have hS := congrArg Prod.fst hz
    have hI := congrArg Prod.snd hz
    change S * (p.A - S) - p.β * I * S = 0 at hS
    change p.β * I * S - q * I = 0 at hI
    have hfactor : I * (p.β * S - q) = 0 := by nlinarith only [hI]
    rcases mul_eq_zero.1 hfactor with hi | hi
    · have : S * (p.A - S) = 0 := by simpa [hi] using hS
      rcases mul_eq_zero.1 this with hs0 | hsA
      · left
        exact Prod.ext hs0 hi
      · right; left
        exact Prod.ext (by change S = p.A; linarith only [hsA]) hi
    · have hSval : S = s := by nlinarith only [hi, hsβ, p.β_pos]
      right; right
      rw [he]
      apply Prod.ext hSval
      apply (eq_div_iff hb).2
      rw [hSval] at hS
      have : s * (p.A - s - p.β * I) = 0 := by nlinarith only [hS]
      have := (mul_eq_zero.1 this).resolve_left (ne_of_gt hs)
      nlinarith
  · rw [he, hlt]
    change (0 < s ∧ 0 < (p.A - s) / p.β) ↔ s < p.A
    constructor
    · intro h
      have hh := (lt_div_iff₀ p.β_pos).1 h.2
      linarith only [hh]
    · intro h
      exact ⟨hs, div_pos (sub_pos.2 h) p.β_pos⟩
  · intro _
    rw [linearType_eq_saddle_iff, hd0]
    exact mul_neg_of_neg_of_pos (by linarith [p.A_pos]) hq
  · intro h
    simp [endemicEq, diseaseFreeEq, h]
  · rintro ⟨hlo, hhi⟩
    have hAs := hlt.1 hlo
    have hbound : p.A - s < s / (4 * p.β) := by
      rw [hR, div_lt_iff₀ hs, hsplit] at hhi
      linarith only [hhi]
    have hbound' := (lt_div_iff₀ hcut).1 hbound
    rw [linearType_eq_stableNode_iff, ht2, hd2]
    refine ⟨mul_pos hq (by linarith), by linarith, ?_⟩
    have hnonneg : 0 ≤ s * (s - 4 * p.β * (p.A - s)) :=
      mul_nonneg hs.le (by nlinarith only [hbound'])
    rw [← hdisc, ht2, hd2] at hnonneg
    linarith
  · intro h
    have hlo : 1 < p.R₀ := by
      have : 0 < 1 / (4 * p.β) := div_pos one_pos hcut
      linarith
    have hAs := hlt.1 hlo
    have hbound : s / (4 * p.β) < p.A - s := by
      rw [hR, lt_div_iff₀ hs, hsplit] at h
      linarith only [h]
    have hbound' := (div_lt_iff₀ hcut).1 hbound
    rw [linearType_eq_stableFocus_iff, ht2, hd2]
    refine ⟨mul_pos hq (by linarith), by linarith, ?_⟩
    have hneg : s * (s - 4 * p.β * (p.A - s)) < 0 :=
      mul_neg_of_pos_of_neg hs (by nlinarith only [hbound'])
    rw [← hdisc, ht2, hd2] at hneg
    linarith
  · intro h
    have hbound : p.A - s = s / (4 * p.β) := by
      rw [hR] at h
      have hh := (div_eq_iff (ne_of_gt hs)).1 h
      rw [hsplit] at hh
      linarith only [hh]
    have hbound' := (div_eq_iff (ne_of_gt hcut)).1 hbound.symm
    have hz : s * (s - 4 * p.β * (p.A - s)) = 0 := by
      have : s - 4 * p.β * (p.A - s) = 0 := by nlinarith only [hbound']
      rw [this, mul_zero]
    rw [← hdisc] at hz
    linarith
  · intro h
    refine ⟨hstable1 h, hnot0, ?_⟩
    rw [isLinearlyStable_iff, hd2]
    have hAs := hgt.1 h
    intro hh
    have := mul_neg_of_pos_of_neg hq (by linarith : p.A - s < 0)
    linarith [hh.2]
  · intro h
    refine ⟨?_, hnot0, ?_⟩
    · rw [isLinearlyStable_iff, ht2, hd2]
      exact ⟨by linarith, mul_pos hq (sub_pos.2 (hlt.1 h))⟩
    · rw [isLinearlyStable_iff]
      have := (linearType_eq_saddle_iff).1 (hsaddle1 h)
      intro hh
      linarith [hh.2]

end Params

end WantedExt.Biology.Epidemiology.LogisticSIRThresholdBelyakovWanted
