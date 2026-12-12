/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.L1PhaseTransition.Lasso
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sample and sparsity ratios, and the Gaussian weak threshold -/

open Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.L1PhaseTransition

/-- Undersampling ratio `n/p`, with `n` the number of samples and `p` the number of markers.
The ratio is interpreted only for positive `p`.

Source: Vattikuti et al., [PMC4078394, Theory of compressed sensing](https://pmc.ncbi.nlm.nih.gov/articles/PMC4078394/). -/
noncomputable def undersampling (n p : ℕ) : ℝ := (n : ℝ) / p

/-- The number of nonzero markers relative to sample count, `k/n`, not `k/p`.

Source: Vattikuti et al., [PMC4078394, Theory of compressed sensing](https://pmc.ncbi.nlm.nih.gov/articles/PMC4078394/). -/
noncomputable def relativeSparsity (k n : ℕ) : ℝ := (k : ℝ) / n

/-- The cone formula uses the proportion of nonzero markers in the ambient space,
`k/p = (k/n)(n/p)`, not the phase diagram's vertical coordinate by itself.

Source: Vattikuti et al., [PMC4078394, Theory of compressed sensing](https://pmc.ncbi.nlm.nih.gov/articles/PMC4078394/); Amelunxen, Lotz, McCoy and Tropp, [arXiv:1303.6672v2, Eq. (4.5)](https://arxiv.org/abs/1303.6672v2).

Cancel the nonzero sample count before dividing by the ambient dimension. -/
theorem ratio_product (k n p : ℕ) (hn : n ≠ 0) :
    relativeSparsity k n * undersampling n p = (k : ℝ) / p := by
  unfold relativeSparsity undersampling
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← mul_div_assoc, div_mul_cancel₀ _ h]

/-- Normalized `ℓ₂` reconstruction error. The ratio is a diagnostic only for a
nonzero signal; the zero-signal recovery result instead uses exact equality.

Source: Vattikuti et al., [PMC4078394, normalized error below Proposition 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC4078394/). -/
noncomputable def relativeError {p : ℕ} (x z : Fin p → ℝ) : ℝ :=
  Real.sqrt (∑ j, (z j - x j) ^ 2) / Real.sqrt (∑ j, x j ^ 2)

/-- The fractional cost of a trial threshold `τ` in the normalized statistical
dimension of the `ℓ₁` descent cone. The second term integrates against the half-normal
law above `τ`; integrating against the full normal on that interval would omit a factor two.

Source: Amelunxen, Lotz, McCoy and Tropp, [arXiv:1303.6672v2, Proposition 4.5 and Eq. (4.5)](https://arxiv.org/abs/1303.6672v2). -/
noncomputable def coneTrial (s τ : ℝ) : ℝ :=
  s * (1 + τ ^ 2) + (1 - s) * (2 * ∫ u in Ioi τ, (u - τ) ^ 2 ∂gaussianReal 0 1)

/-- The weak Gaussian boundary as a function of ambient sparsity. In the source's
phase plane its implicit equation is `δ = coneThreshold (ρ*δ)`.

Source: Amelunxen, Lotz, McCoy and Tropp, [arXiv:1303.6672v2, Theorem II and Eq. (4.5)](https://arxiv.org/abs/1303.6672v2). -/
noncomputable def coneThreshold (s : ℝ) : ℝ := sInf (coneTrial s '' Ici 0)

/-- At threshold zero the normalized cone cost is one for any ambient sparsity.
The one-sided standard normal second moment is `1/2`, so the factor of two matters.

Source: Amelunxen, Lotz, McCoy and Tropp, [arXiv:1303.6672v2, Eq. (4.5)](https://arxiv.org/abs/1303.6672v2).

Reflection pairs the two half-lines and the standard Gaussian has second moment one. -/
theorem coneTrial_zero (s : ℝ) : coneTrial s 0 = 1 := by
  let G := gaussianReal 0 1
  let g := (Ioi (0 : ℝ)).indicator (fun u : ℝ => u ^ 2)
  have hm : MeasurePreserving (fun u : ℝ => -u) G G :=
    ⟨by fun_prop, by simp [G, gaussianReal_map_neg]⟩
  have hLp : MemLp (fun u : ℝ => u) 2 G := memLp_id_gaussianReal 2
  have hG : ∫ u : ℝ, u ^ 2 ∂G = 1 := by
    have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub hLp] at hvar
    simpa [G, Pi.pow_apply, integral_id_gaussianReal] using hvar
  have hi : Integrable g G := hLp.integrable_sq.indicator measurableSet_Ioi
  have hr : (∫ u, g (-u) ∂G) = ∫ u, g u ∂G := by
    rw [← integral_map hm.measurable.aemeasurable (hm.map_eq.symm ▸ hi.aestronglyMeasurable),
      hm.map_eq]
  have hsum : (fun u : ℝ => g u + g (-u)) = fun u => u ^ 2 := by
    funext u
    rcases lt_trichotomy u 0 with h | rfl | h
    · simp [g, not_lt_of_gt h, neg_pos.mpr h]
    · simp [g]
    · simp [g, h, not_lt_of_gt h]
  have hI : (∫ u, g u ∂G) + (∫ u, g (-u) ∂G) = 1 := by
    have hneg : Integrable (fun u : ℝ => g (-u)) G := hm.integrable_comp_of_integrable hi
    calc
      _ = ∫ u, (g u + g (-u)) ∂G := (integral_add hi hneg).symm
      _ = _ := by rw [hsum, hG]
  rw [hr] at hI
  have htail : 2 * (∫ u in Ioi (0 : ℝ), u ^ 2 ∂G) = 1 := by
    have hh : (∫ u, g u ∂G) = ∫ u in Ioi (0 : ℝ), u ^ 2 ∂G :=
      integral_indicator measurableSet_Ioi
    rw [hh] at hI
    linarith
  unfold coneTrial
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_one, sub_zero]
  change s + (1 - s) * (2 * ∫ u in Ioi (0 : ℝ), u ^ 2 ∂G) = 1
  rw [htail, mul_one]
  ring

/-- A dense fixed signal has normalized statistical dimension one. The proportional
transition statement concerns strictly interior sparsity; this is a boundary check
of the formula, not a separate probability statement.

Source: Amelunxen, Lotz, McCoy and Tropp, [arXiv:1303.6672v2, Eq. (4.5)](https://arxiv.org/abs/1303.6672v2).

At ambient sparsity one, the tail term vanishes and `τ=0` is optimal. -/
theorem coneThreshold_dense : coneThreshold 1 = 1 := by
  have h : IsLeast (coneTrial 1 '' Ici 0) 1 := by
    refine ⟨⟨0, le_rfl, by simp [coneTrial]⟩, ?_⟩
    rintro _ ⟨τ, _, rfl⟩
    simp [coneTrial, sq_nonneg]
  exact h.csInf_eq

/-- I.i.d. centered Gaussian entries, taken to have variance one. A different common
positive variance just rescales the matrix by a nonzero factor.

Source: Amelunxen, Lotz, McCoy and Tropp, [arXiv:1303.6672v2, Theorem II](https://arxiv.org/abs/1303.6672v2); Vattikuti et al., [PMC4078394, Proposition 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC4078394/). -/
noncomputable def gaussianDesign (n p : ℕ) : Measure (Fin n → Fin p → ℝ) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1

/-- Recovery probability over the design for one fixed signal. The event is not
quantified over all signals inside the probability.

Source: Vattikuti et al., [PMC4078394, Proposition 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC4078394/); Amelunxen, Lotz, McCoy and Tropp, [arXiv:1303.6672v2, Theorem II](https://arxiv.org/abs/1303.6672v2). -/
noncomputable def successProbability {n p : ℕ} (x : Fin p → ℝ) : ℝ :=
  (gaussianDesign n p).real {A | Recovers A x}

end Domains.Biology.StatisticalGenetics.L1PhaseTransition
