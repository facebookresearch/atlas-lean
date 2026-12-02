/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Equality in the Cauchy-Schwarz inequality for integrals

For square-integrable real functions `f` and `g` on a measure space,
`|∫ f g| ≤ ∫ |f g| ≤ √(∫ f² · ∫ g²)`: the first inequality is
`MeasureTheory.norm_integral_le_integral_norm`, the second is Hölder's inequality
`MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg` with exponents `2` and `2`. This file
characterises equality in `|∫ f g| ≤ √(∫ f² · ∫ g²)`, the Cauchy-Schwarz inequality in `L²`: it
holds exactly when one of the functions is almost everywhere a constant multiple of the other.
For random variables it is the equality case of `|E(XY)| ≤ √(E(X²) E(Y²))`.

## Main results

* `MeasureTheory.abs_integral_mul_eq_sqrt_iff`: equality in the Cauchy-Schwarz inequality for
  integrals.

## References

* S. Boisgérault, T. Romary, E. Chautru and P. Bernard, *Calcul Différentiel, Intégral et
  Stochastique* (CDIS), Mines Paris, chapter Probabilités II, "Inégalité de Cauchy-Schwarz",
  <https://github.com/boisgera/CDIS> at commit `afa15a2`. The course's titles are licensed
  under CC BY-NC-SA 4.0.

The proof is adapted from `CDIS.cauchy_schwarz` in the archived
`Atlas/CDISProbability/Code/Bridges/ChapterII.lean` at revision `58bec24aac8a` (see
`docs/provenance/cdis-probability-migration.md`).
-/

@[expose] public section

open MeasureTheory Filter

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `∫ f g` is the inner product of `f` and `g` in `L²`. -/
private lemma inner_toLp_two {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    @inner ℝ _ _ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  simp [h1, h2, mul_comm]

/-- `√(∫ f²)` is the norm of `f` in `L²`. -/
private lemma norm_toLp_two {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = √(∫ x, f x ^ 2 ∂μ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_toLp_two hf hf]
  simp [sq]

/-- **Equality in the Cauchy-Schwarz inequality for integrals.** Let $\mu$ be a measure on $\alpha$
and let $f, g : \alpha \to \mathbb{R}$ be square integrable with respect to $\mu$. Then
$\left|\int f g \, d\mu\right| = \sqrt{\int f^2 \, d\mu \cdot \int g^2 \, d\mu}$ if and only if
$f = c g$ $\mu$-almost everywhere for some real $c$, or $g = c f$ $\mu$-almost everywhere for some
real $c$. -/
theorem abs_integral_mul_eq_sqrt_iff {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| = √((∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ) ↔
      (∃ c : ℝ, f =ᵐ[μ] fun x ↦ c * g x) ∨ ∃ c : ℝ, g =ᵐ[μ] fun x ↦ c * f x := by
  have htfae : ‖@inner ℝ _ _ (hf.toLp f) (hg.toLp g)‖ = ‖hf.toLp f‖ * ‖hg.toLp g‖ ↔
      hf.toLp f = 0 ∨ ∃ r : ℝ, hg.toLp g = r • hf.toLp f :=
    (norm_inner_eq_norm_tfae (𝕜 := ℝ) _ _).out 1 3
  rw [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _), ← norm_toLp_two hf, ← norm_toLp_two hg,
    ← inner_toLp_two hf hg, ← Real.norm_eq_abs, htfae]
  have hzero : hf.toLp f = 0 ↔ f =ᵐ[μ] 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    exact ⟨fun h ↦ hf.coeFn_toLp.symm.trans h, fun h ↦ hf.coeFn_toLp.trans h⟩
  have hmul : ∀ r : ℝ, hg.toLp g = r • hf.toLp f ↔ g =ᵐ[μ] fun x ↦ r * f x := by
    intro r
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    rfl
  simp only [hzero, hmul]
  constructor
  · rintro (h | ⟨r, h⟩)
    · exact Or.inl ⟨0, h.trans (Eventually.of_forall fun x ↦ by simp)⟩
    · exact Or.inr ⟨r, h⟩
  · rintro (⟨c, h⟩ | ⟨r, h⟩)
    · rcases eq_or_ne c 0 with rfl | hc
      · exact Or.inl (h.trans (Eventually.of_forall fun x ↦ by simp))
      · refine Or.inr ⟨c⁻¹, ?_⟩
        filter_upwards [h] with x hx
        rw [hx, inv_mul_cancel_left₀ hc]
    · exact Or.inr ⟨r, h⟩

end MeasureTheory
