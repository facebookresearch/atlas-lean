/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ConstantInputRelaxation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Splicing kinetics and RNA velocity

For one gene in one cell, unspliced RNA `u` is transcribed at rate `α`, spliced at rate `β` and
spliced RNA `s` is degraded at rate `γ`:

  `u̇ = α - β u`,  `ṡ = β u - γ s`,  `u(0) = u₀`, `s(0) = s₀`.

The RNA velocity of the gene is `ṡ = β u - γ s` (`rnaVelocity`), and `IsSplicingSolution`
says that a pair `(u, s)` solves this initial value problem on `[0, ∞)`.

Unspliced RNA is the constant-input relaxation `amount β α u₀` of
`MathlibExt.Analysis.ODE.ConstantInputRelaxation`, and `spliced` is the explicit spliced RNA.

* `splicing_solution` (for `γ ≠ 0`): the pair `(amount β α u₀, spliced α β γ u₀ s₀)` solves the
  problem on `[0, ∞)`, every solution equals it there, and for `β ≠ 0`
  `u(t) = u₀ e^{-βt} + (α / β)(1 - e^{-βt})`; `spliced` takes the resonant formula when `β = γ`.
* `splicing_steady_state` (for `β ≠ 0`, `γ > 0`): the steady state is `u* = α / β`,
  `s* = α / γ`; as `α ≥ 0` varies the steady states fill the half-line `u = γ̃ s`, `s ≥ 0`, with
  `γ̃ = γ / β`; two pairs `(β, γ)` give the same set of steady states exactly when they have the
  same ratio `γ̃`; and `β = γ / γ̃`.
* `splicing_labelling` (for `β ≠ 0`, `γ ≠ 0`, `β ≠ γ`): every solution of a pulse (labelled
  species starting from zero, transcription rate `ρ α`) or a chase (no labelled synthesis) is
  given by the pulse or chase formulas, and for a pulse with `ρ = 1` and `t > 0` the
  transcription rate is `α = β u_l(t) / (1 - e^{-βt})`, so the unspliced velocity is
  `α - β u = β u_l(t) / (1 - e^{-βt}) - β u`.

## References

* X. Qiu, Y. Zhang, J. D. Martin-Rufino, C. Weng, S. Hosseinzadeh, D. Yang, A. N. Pogson,
  M. Y. Hein, K. H. J. Min, L. Wang, et al., "Mapping transcriptomic vector fields of single
  cells", Cell 185 (2022), https://doi.org/10.1016/j.cell.2021.12.045, PMCID PMC9332140,
  STAR Methods.
* G. La Manno, R. Soldatov, A. Zeisel, et al., "RNA velocity of single cells", Nature 560
  (2018), 494–498, https://doi.org/10.1038/s41586-018-0414-6.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.SplicingKinetics

open Set
open MathlibExt.Biology.Biophysics.CompartmentKinetics
  (amount amount_zero hasDerivAt_amount amount_eq_of_ne_zero amount_rate_zero amount_bolus)

/-- **RNA velocity.** For a gene with splicing rate `β` and degradation rate `γ` of spliced RNA,
the RNA velocity at unspliced amount `u` and spliced amount `s` is `β u - γ s`, the rate of
change `ṡ` of spliced RNA.

Source: X. Qiu, Y. Zhang, J. D. Martin-Rufino, et al., "Mapping transcriptomic vector fields of
single cells", Cell 185 (2022), https://doi.org/10.1016/j.cell.2021.12.045, STAR Methods,
"Limitations of conventional RNA velocity methods for scRNA-seq experiments without metabolic
labeling" (Model 1, after G. La Manno et al., Nature 560 (2018)). -/
def rnaVelocity (β γ u s : ℝ) : ℝ :=
  β * u - γ * s

/-- **The splicing model as an initial value problem on `[0, ∞)`.** For real transcription rate
`α`, splicing rate `β`, degradation rate `γ` and initial amounts `u₀`, `s₀`, a pair of functions
`u, s : ℝ → ℝ` solves the model when `u(0) = u₀`, `s(0) = s₀` and, at every `t ≥ 0`, `u` has
derivative `α - β u(t)` and `s` has derivative `β u(t) - γ s(t)` (the RNA velocity), both
derivatives taken within `[0, ∞)`, so one-sided at `t = 0`.

Source: X. Qiu, Y. Zhang, J. D. Martin-Rufino, et al., "Mapping transcriptomic vector fields of
single cells", Cell 185 (2022), https://doi.org/10.1016/j.cell.2021.12.045, STAR Methods,
"Limitations of conventional RNA velocity methods for scRNA-seq experiments without metabolic
labeling" (Model 1, `u̇ = α - βu`, `ṡ = βu - γs`); the initial values are those of "Estimating
absolute RNA velocity for metabolic labeling–based scRNA-seq experiments across various
labeling strategies". -/
def IsSplicingSolution (α β γ u₀ s₀ : ℝ) (u s : ℝ → ℝ) : Prop :=
  u 0 = u₀ ∧ s 0 = s₀ ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt u (α - β * u t) (Ici 0) t ∧
      HasDerivWithinAt s (rnaVelocity β γ (u t) (s t)) (Ici 0) t

/-- **Spliced RNA in the splicing model.** For real transcription rate `α`, splicing rate `β`,
degradation rate `γ` and initial amounts `u₀`, `s₀`, the spliced RNA at time `t` is
`s(t) = s₀ e^{-γt} + (α / γ)(1 - e^{-γt}) + ((α - β u₀) / (γ - β))(e^{-γt} - e^{-βt})` when
`β ≠ γ`, and `s(t) = s₀ e^{-γt} + (α / γ)(1 - e^{-γt}) + (β u₀ - α) t e^{-γt}` when `β = γ`.
The formula is taken for all real parameters, with division by zero read as `0`.

Source: X. Qiu, Y. Zhang, J. D. Martin-Rufino, et al., "Mapping transcriptomic vector fields of
single cells", Cell 185 (2022), https://doi.org/10.1016/j.cell.2021.12.045, STAR Methods,
"Estimating absolute RNA velocity for metabolic labeling–based scRNA-seq experiments across
various labeling strategies" (the Model 3 solutions for `s_l`, including the case `β = γ`,
printed with transcription rate `ρα` and said to be the Model 1 solutions). -/
noncomputable def spliced (α β γ u₀ s₀ t : ℝ) : ℝ :=
  if β = γ then
    s₀ * Real.exp (-γ * t) + α / γ * (1 - Real.exp (-γ * t)) +
      (β * u₀ - α) * t * Real.exp (-γ * t)
  else
    s₀ * Real.exp (-γ * t) + α / γ * (1 - Real.exp (-γ * t)) +
      (α - β * u₀) / (γ - β) * (Real.exp (-γ * t) - Real.exp (-β * t))

/-- **Steady states of the splicing model.** For real `β` (splicing rate) and `γ` (degradation
rate), the set of points `(α / β, α / γ)` of the plane for `α ≥ 0`, with division by zero read
as `0`; for `β ≠ 0` and `γ ≠ 0` these are the steady states of `u̇ = α - β u`, `ṡ = β u - γ s` as
the transcription rate `α ≥ 0` varies.

Source: X. Qiu, Y. Zhang, J. D. Martin-Rufino, et al., "Mapping transcriptomic vector fields of
single cells", Cell 185 (2022), https://doi.org/10.1016/j.cell.2021.12.045, STAR Methods,
"Limitations of conventional RNA velocity methods for scRNA-seq experiments without metabolic
labeling" (steady-state cells used in the regression of `u` on `s`); the source does not define
this set. -/
noncomputable def steadyStates (β γ : ℝ) : Set (ℝ × ℝ) :=
  (fun α : ℝ => (α / β, α / γ)) '' Ici 0

/-- The derivative of `t ↦ e^{-k t}` is `e^{-k t} · (-k)`. -/
private theorem hasDerivAt_exp_neg_mul (k t : ℝ) :
    HasDerivAt (fun t => Real.exp (-k * t)) (Real.exp (-k * t) * (-k)) t := by
  simpa using ((hasDerivAt_id t).const_mul (-k)).exp

/-- `β · amount β α u₀ t = α + (β u₀ - α) e^{-βt}` for every real `β`, including `β = 0`. -/
private theorem mul_amount (α β u₀ t : ℝ) :
    β * amount β α u₀ t = α + (β * u₀ - α) * Real.exp (-β * t) := by
  rcases eq_or_ne β 0 with rfl | hβ
  · simp [amount_rate_zero]
  · rw [amount_eq_of_ne_zero hβ]
    field_simp

/-- `spliced α β γ u₀ s₀` has derivative `β u(t) - γ s(t)` at every `t`, with
`u = amount β α u₀`, when `γ ≠ 0`. -/
private theorem hasDerivAt_spliced {α β γ : ℝ} (u₀ s₀ t : ℝ) (hγ : γ ≠ 0) :
    HasDerivAt (spliced α β γ u₀ s₀)
      (rnaVelocity β γ (amount β α u₀ t) (spliced α β γ u₀ s₀ t)) t := by
  have eγ := hasDerivAt_exp_neg_mul γ t
  have eβ := hasDerivAt_exp_neg_mul β t
  by_cases hβγ : β = γ
  · subst hβγ
    have h := ((eγ.const_mul s₀).add ((eγ.const_sub 1).const_mul (α / β))).add
      ((((hasDerivAt_id t).const_mul (β * u₀ - α)).mul eγ))
    have hfun : spliced α β β u₀ s₀ = fun t => s₀ * Real.exp (-β * t) +
        α / β * (1 - Real.exp (-β * t)) + (β * u₀ - α) * id t * Real.exp (-β * t) := by
      funext y
      simp [spliced]
    rw [hfun]
    convert h using 1
    simp only [rnaVelocity, mul_amount, id]
    field_simp
    ring
  · have h := ((eγ.const_mul s₀).add ((eγ.const_sub 1).const_mul (α / γ))).add
      ((eγ.sub eβ).const_mul ((α - β * u₀) / (γ - β)))
    have hfun : spliced α β γ u₀ s₀ = fun t => s₀ * Real.exp (-γ * t) +
        α / γ * (1 - Real.exp (-γ * t)) +
          (α - β * u₀) / (γ - β) * (Real.exp (-γ * t) - Real.exp (-β * t)) := by
      funext y
      simp [spliced, hβγ]
    rw [hfun]
    have hγβ : γ - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβγ)
    convert h using 1
    simp only [rnaVelocity, mul_amount]
    field_simp
    ring

/-- A function that vanishes at `0` and has derivative `-k w(t)` within `[0, ∞)` at every
`t ≥ 0` vanishes on `[0, ∞)`: `e^{kt} w(t)` has derivative `0` there. -/
private theorem eq_zero_of_hasDerivWithinAt {w : ℝ → ℝ} {k : ℝ} (h0 : w 0 = 0)
    (hw : ∀ t, 0 ≤ t → HasDerivWithinAt w (-k * w t) (Ici 0) t) :
    ∀ t, 0 ≤ t → w t = 0 := by
  have hg : ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun t => Real.exp (k * t) * w t) 0 (Ici 0) t := by
    intro t ht
    have he : HasDerivAt (fun t => Real.exp (k * t)) (Real.exp (k * t) * k) t := by
      simpa using ((hasDerivAt_id t).const_mul k).exp
    convert he.hasDerivWithinAt.mul (hw t ht) using 1
    ring
  intro t ht
  have hcont : ContinuousOn (fun t => Real.exp (k * t) * w t) (Icc 0 t) := fun x hx =>
    (hg x hx.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hder : ∀ x ∈ Ico 0 t,
      HasDerivWithinAt (fun t => Real.exp (k * t) * w t) 0 (Ici x) x := fun x hx =>
    (hg x hx.1).mono (Ici_subset_Ici.mpr hx.1)
  have hconst := constant_of_has_deriv_right_zero hcont hder t ⟨ht, le_rfl⟩
  simp only [mul_zero, Real.exp_zero, h0] at hconst
  exact (mul_eq_zero.mp hconst).resolve_left (Real.exp_pos _).ne'

/-- **Solution of the splicing model.** Let `α, β, γ, u₀, s₀` be real numbers with `γ ≠ 0`, and
consider `u̇ = α - β u`, `ṡ = β u - γ s` with `u(0) = u₀`, `s(0) = s₀`, on `[0, ∞)` with
derivatives taken within `[0, ∞)`. Let `u` be the solution of `u̇ = α - β u`, `u(0) = u₀` on
the whole real line (`u(t) = u₀ + α t` when `β = 0`), and let
`s(t) = s₀ e^{-γt} + (α / γ)(1 - e^{-γt}) + ((α - β u₀) / (γ - β))(e^{-γt} - e^{-βt})` when
`β ≠ γ`, and `s(t) = s₀ e^{-γt} + (α / γ)(1 - e^{-γt}) + (β u₀ - α) t e^{-γt}` when `β = γ`.

* The pair `(u, s)` solves the problem.
* Every pair that solves the problem equals `(u, s)` at every `t ≥ 0`.
* When `β ≠ 0`, `u(t) = u₀ e^{-βt} + (α / β)(1 - e^{-βt})` for every real `t`.

Source: X. Qiu, Y. Zhang, J. D. Martin-Rufino, et al., "Mapping transcriptomic vector fields of
single cells", Cell 185 (2022), https://doi.org/10.1016/j.cell.2021.12.045, STAR Methods,
"Limitations of conventional RNA velocity methods for scRNA-seq experiments without metabolic
labeling" (Model 1) and "Estimating absolute RNA velocity for metabolic labeling–based
scRNA-seq experiments across various labeling strategies" (the Model 3 solutions, including
the case `β = γ`, printed with transcription rate `ρα` and said to be the Model 1 solutions);
derived here: the uniqueness of the solution, the case `β = 0`, and the statement for any real
`α`, `β` and nonzero `γ`. -/
theorem splicing_solution {α β γ : ℝ} (u₀ s₀ : ℝ) (hγ : γ ≠ 0) :
    IsSplicingSolution α β γ u₀ s₀ (amount β α u₀) (spliced α β γ u₀ s₀) ∧
    (∀ u s : ℝ → ℝ, IsSplicingSolution α β γ u₀ s₀ u s →
      ∀ t, 0 ≤ t → u t = amount β α u₀ t ∧ s t = spliced α β γ u₀ s₀ t) ∧
    (β ≠ 0 → ∀ t, amount β α u₀ t = u₀ * Real.exp (-β * t) + α / β * (1 - Real.exp (-β * t))) := by
  have hs0 : spliced α β γ u₀ s₀ 0 = s₀ := by unfold spliced; split_ifs <;> simp
  refine ⟨⟨amount_zero β α u₀, hs0, fun t _ => ⟨(hasDerivAt_amount β α u₀ t).hasDerivWithinAt,
    (hasDerivAt_spliced u₀ s₀ t hγ).hasDerivWithinAt⟩⟩, ?_, fun hβ t => ?_⟩
  · rintro u s ⟨hu, hs, hd⟩
    have hU : ∀ t, 0 ≤ t → u t = amount β α u₀ t := by
      have := eq_zero_of_hasDerivWithinAt (w := fun t => u t - amount β α u₀ t) (k := β)
        (by simp [hu]) (fun t ht => by
          convert (hd t ht).1.sub (hasDerivAt_amount β α u₀ t).hasDerivWithinAt using 1
          ring)
      exact fun t ht => sub_eq_zero.mp (this t ht)
    have hS := eq_zero_of_hasDerivWithinAt (w := fun t => s t - spliced α β γ u₀ s₀ t) (k := γ)
      (by simp [hs, hs0]) (fun t ht => by
        convert (hd t ht).2.sub (hasDerivAt_spliced u₀ s₀ t hγ).hasDerivWithinAt using 1
        simp only [rnaVelocity, hU t ht]
        ring)
    exact fun t ht => ⟨hU t ht, sub_eq_zero.mp (hS t ht)⟩
  · rw [amount_eq_of_ne_zero hβ]
    ring

/-- **Steady state of the splicing model and the ratio it identifies.** Let
`β ≠ 0` be the splicing rate and `γ > 0` the degradation rate, and write `γ̃ = γ / β`.

* For a real transcription rate `α`, a point `(u, s)` is a steady state of
  `u̇ = α - β u`, `ṡ = β u - γ s` (both right-hand sides vanish) if and only if `u = α / β` and
  `s = α / γ`; in particular `u* = γ̃ s*`.
* As `α ≥ 0` varies, the steady states `(α / β, α / γ)` fill exactly the half-line
  `{(u, s) | s ≥ 0, u = γ̃ s}`.
* For a second pair `β' ≠ 0`, `γ' > 0`, the two sets of steady states are equal if and only if
  `γ / β = γ' / β'`, so the set of steady states determines `γ̃` and nothing more about `β` and
  `γ`.
* `β = γ / γ̃`.

Source: X. Qiu, Y. Zhang, J. D. Martin-Rufino, et al., "Mapping transcriptomic vector fields of
single cells", Cell 185 (2022), https://doi.org/10.1016/j.cell.2021.12.045, STAR Methods,
"Limitations of conventional RNA velocity methods for scRNA-seq experiments without metabolic
labeling" (the pseudo-steady-state relation `βu = γs`, `u = γ̃ s`, the regression for `γ̃`, and
the remark that the conventional velocity is only relative to `β`) and "Kinetics (pulse)
experiment" (`β = γ / γ̃`); derived here: the steady state `(α / β, α / γ)` of both equations,
the description of the set of steady states, the identifiability statement, and the statement
for any nonzero `β`. -/
theorem splicing_steady_state {β γ : ℝ} (hβ : β ≠ 0) (hγ : 0 < γ) :
    (∀ α u s : ℝ, (α - β * u = 0 ∧ rnaVelocity β γ u s = 0) ↔ (u = α / β ∧ s = α / γ)) ∧
    (∀ α : ℝ, α / β = γ / β * (α / γ)) ∧
    steadyStates β γ = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.1 = γ / β * p.2} ∧
    (∀ β' γ' : ℝ, β' ≠ 0 → 0 < γ' →
      (steadyStates β γ = steadyStates β' γ' ↔ γ / β = γ' / β')) ∧
    β = γ / (γ / β) := by
  have hγ0 := hγ.ne'
  have hset : ∀ {β γ : ℝ}, β ≠ 0 → 0 < γ →
      steadyStates β γ = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.1 = γ / β * p.2} := by
    intro β γ hβ hγ
    ext ⟨u, s⟩
    simp only [steadyStates, mem_image, mem_Ici, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨α, hα, rfl, rfl⟩
      exact ⟨div_nonneg hα hγ.le, by field_simp⟩
    · rintro ⟨hs, rfl⟩
      exact ⟨γ * s, mul_nonneg hγ.le hs, by field_simp, by field_simp⟩
  refine ⟨?_, fun α => by field_simp, hset hβ hγ, ?_, by field_simp⟩
  · intro α u s
    simp only [rnaVelocity]
    constructor
    · rintro ⟨h1, h2⟩
      have hu : u = α / β := by field_simp; linarith
      refine ⟨hu, ?_⟩
      rw [hu] at h2
      field_simp at h2 ⊢
      linarith
    · rintro ⟨rfl, rfl⟩
      constructor <;> field_simp <;> ring
  · intro β' γ' hβ' hγ'
    rw [hset hβ hγ, hset hβ' hγ']
    constructor
    · intro h
      have hmem : ((γ / β * 1, 1) : ℝ × ℝ) ∈ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.1 = γ' / β' * p.2} :=
        h ▸ ⟨zero_le_one, rfl⟩
      simpa using hmem.2
    · intro h
      rw [h]

/-- The pulse and chase formulas and the pulse estimate, as identities of the explicit solution. -/
private theorem labelling_formulas {β γ : ℝ} (hβ : β ≠ 0) (hβγ : β ≠ γ) (t : ℝ) :
    (∀ ρ α : ℝ, amount β (ρ * α) 0 t = ρ * α / β * (1 - Real.exp (-β * t)) ∧
      spliced (ρ * α) β γ 0 0 t = ρ * α / γ * (1 - Real.exp (-γ * t)) +
        ρ * α / (γ - β) * (Real.exp (-γ * t) - Real.exp (-β * t))) ∧
    (∀ u₀ s₀ : ℝ, amount β 0 u₀ t = u₀ * Real.exp (-β * t) ∧
      spliced 0 β γ u₀ s₀ t = s₀ * Real.exp (-γ * t) -
        β * u₀ / (γ - β) * (Real.exp (-γ * t) - Real.exp (-β * t))) ∧
    (0 < t → ∀ α : ℝ, α = β * amount β α 0 t / (1 - Real.exp (-β * t))) := by
  have hγβ : γ - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβγ)
  refine ⟨fun ρ α => ⟨?_, by simp [spliced, hβγ]⟩, fun u₀ s₀ => ⟨amount_bolus β u₀ t, ?_⟩,
    fun ht α => ?_⟩
  · rw [amount_eq_of_ne_zero hβ]
    ring
  · simp only [spliced, hβγ, ite_false]
    field_simp
    ring
  · have hden : 1 - Real.exp (-β * t) ≠ 0 := by
      rw [sub_ne_zero, ne_comm, Ne, Real.exp_eq_one_iff]
      exact mul_ne_zero (neg_ne_zero.mpr hβ) ht.ne'
    rw [eq_div_iff hden, mul_amount]
    ring

/-- **Labelling experiments in the splicing model.** Let `β ≠ 0` be the splicing rate and
`γ ≠ 0` the degradation rate, with `β ≠ γ`. Let labelled unspliced and spliced RNA
`u_l, s_l : ℝ → ℝ` solve `u̇_l = a - β u_l`, `ṡ_l = β u_l - γ s_l` on `[0, ∞)`, with derivatives
taken within `[0, ∞)`, for a constant labelled transcription rate `a`.

* Pulse: if `a = ρ α` (`ρ` a labelling-efficiency factor) and `u_l(0) = s_l(0) = 0`, then for
  every `t ≥ 0`, `u_l(t) = (ρα / β)(1 - e^{-βt})` and
  `s_l(t) = (ρα / γ)(1 - e^{-γt}) + (ρα / (γ - β))(e^{-γt} - e^{-βt})`.
* Chase: if `a = 0`, `u_l(0) = u_{l,0}` and `s_l(0) = s_{l,0}`, then for every `t ≥ 0`,
  `u_l(t) = u_{l,0} e^{-βt}` and
  `s_l(t) = s_{l,0} e^{-γt} - (β u_{l,0} / (γ - β))(e^{-γt} - e^{-βt})`.
* Pulse with `ρ = 1`: if `a = α` and `u_l(0) = s_l(0) = 0`, then for every `t > 0`,
  `α = β u_l(t) / (1 - e^{-βt})`, and for every `u`, `α - β u = β u_l(t) / (1 - e^{-βt}) - β u`.

Source: X. Qiu, Y. Zhang, J. D. Martin-Rufino, et al., "Mapping transcriptomic vector fields of
single cells", Cell 185 (2022), https://doi.org/10.1016/j.cell.2021.12.045, STAR Methods,
"Estimating absolute RNA velocity for metabolic labeling–based scRNA-seq experiments across
various labeling strategies" (the Model 3 solutions with transcription rate `ρα`), "Kinetics
(pulse) experiment" (the pulse solutions for `ρ = 1` and the unspliced velocity
`u̇ = α - βu = βu_l / (1 - e^{-βt}) - βu`) and "Degradation (chase) experiments" (the chase
solutions); derived here: the pulse solutions with `ρ`, the formula for `α`, that every solution
of the labelled problem is given by these formulas, and the statement for any nonzero `β`, `γ`
with `β ≠ γ`. -/
theorem splicing_labelling {β γ : ℝ} (hβ : β ≠ 0) (hγ : γ ≠ 0) (hβγ : β ≠ γ) :
    (∀ ρ α : ℝ, ∀ u s : ℝ → ℝ, IsSplicingSolution (ρ * α) β γ 0 0 u s → ∀ t, 0 ≤ t →
      u t = ρ * α / β * (1 - Real.exp (-β * t)) ∧
      s t = ρ * α / γ * (1 - Real.exp (-γ * t)) +
        ρ * α / (γ - β) * (Real.exp (-γ * t) - Real.exp (-β * t))) ∧
    (∀ u₀ s₀ : ℝ, ∀ u s : ℝ → ℝ, IsSplicingSolution 0 β γ u₀ s₀ u s → ∀ t, 0 ≤ t →
      u t = u₀ * Real.exp (-β * t) ∧
      s t = s₀ * Real.exp (-γ * t) -
        β * u₀ / (γ - β) * (Real.exp (-γ * t) - Real.exp (-β * t))) ∧
    (∀ α : ℝ, ∀ u s : ℝ → ℝ, IsSplicingSolution α β γ 0 0 u s → ∀ t, 0 < t → ∀ v : ℝ,
      α = β * u t / (1 - Real.exp (-β * t)) ∧
      α - β * v = β * u t / (1 - Real.exp (-β * t)) - β * v) := by
  refine ⟨fun ρ α u s h t ht => ?_, fun u₀ s₀ u s h t ht => ?_, fun α u s h t ht v => ?_⟩
  · obtain ⟨hu, hs⟩ := (splicing_solution 0 0 hγ).2.1 u s h t ht
    rw [hu, hs]
    exact (labelling_formulas hβ hβγ t).1 ρ α
  · obtain ⟨hu, hs⟩ := (splicing_solution u₀ s₀ hγ).2.1 u s h t ht
    rw [hu, hs]
    exact (labelling_formulas hβ hβγ t).2.1 u₀ s₀
  · obtain ⟨hu, -⟩ := (splicing_solution 0 0 hγ).2.1 u s h t ht.le
    have hα := (labelling_formulas hβ hβγ t).2.2 ht α
    rw [hu]
    exact ⟨hα, by rw [← hα]⟩

end Domains.Biology.Dynamics.SplicingKinetics
