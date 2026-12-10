/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.AdditionalFoodPredatorPest
public import Domains.Biology.Ecology.RosenzweigMacArthur
public import MathlibExt.Analysis.ODE.LocalExponentialStability
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Coexistence in the additional-food predator–pest model

In the additional-food predator–pest model (`Domains.Biology.Ecology.AdditionalFoodPredatorPest`)

  `x' = x (1 - x / γ) - x y / (1 + α ξ + x)`,
  `y' = β (x + ξ) y / (1 + α ξ + x) - δ y`,

let `δ̂ = δ - β ξ / (1 + α ξ)` (`effectiveDeath`), the predator's per-capita death rate net of the
additional food at zero pest density. Verma, Banerjee and Parshad state that, when
`γ < (1 + α ξ) (β + δ̂) / (β - δ̂)`, the coexistence state is globally asymptotically stable
(their Corollary 1); without `δ̂ > 0` this fails, since for `δ̂ < 0` and
`δ < β` the predator density tends to infinity (`AdditionalFoodPredatorPest.infiniteTime_blowUp`,
part 1). This module proves it when moreover `δ̂ > 0` and a positive coexistence equilibrium exists
(`coexistence_globallyAsymptoticallyStable`): the model is then, at positive densities, a
Rosenzweig–MacArthur model to which case (ii), as listed by Cheng (1981, §1, pp. 541–542),
applies.

## Main results

* `positiveEquilibrium`: for `x, y > 0`, `(x, y)` is an equilibrium exactly when
  `(β - δ) x = (1 + α ξ) δ̂` and `y = (1 - x / γ) (1 + α ξ + x)`; if `δ̂ > 0`, a positive
  equilibrium exists exactly when `δ < β` and `x* = (1 + α ξ) δ̂ / (β - δ) < γ`, and it is then
  `(x*, (1 - x* / γ) (1 + α ξ + x*))`.
* `coexistence_forces`: `δ̂ > 0` together with a positive equilibrium forces `δ < β` and `δ̂ ≤ δ`,
  with `δ̂ < δ` exactly when `ξ > 0`; and some parameters have a positive equilibrium with
  `δ̂ < 0`.
* `threshold_gt`: if `0 < δ̂ < β`, then `(β + δ̂) / (β - δ̂) > 1`, so the threshold
  `(1 + α ξ) (β + δ̂) / (β - δ̂)` exceeds the classical one, `1 + α ξ`.
* `coexistence_isLocallyExponentiallyStable`: if `δ̂ > 0` and `(x, y)` is a positive equilibrium,
  then `γ < 1 + α ξ + 2 x` makes `(x, y)` locally exponentially stable; the threshold of the
  global theorem implies `γ < 1 + α ξ + 2 x`, so under the global theorem's hypotheses `(x, y)` is
  locally exponentially stable and Lyapunov stable, which is the stability half of global
  asymptotic stability.
* `rosenzweigMacArthur_reduction`: if `δ̂ > 0`, `δ < β` and `x* < γ ≤ 1 + α ξ + 2 x*`, the model
  agrees, at pest densities above `-(1 + α ξ)`, with the Rosenzweig–MacArthur model with
  prey growth rate `1`, carrying capacity `γ`, maximal rate and yield `β - δ + δ̂`,
  half-saturation constant `1 + α ξ` and death rate `δ̂`. That model satisfies the hypotheses
  of case (ii) as listed by Cheng (1981, §1, pp. 541–542), with break-even density `x*` and
  coexistence equilibrium
  `(x*, y*)`, so if its positive solutions converge to `(x*, y*)`, so do those of the
  additional-food model.
* `coexistence_globallyAsymptoticallyStable`: **global stability of coexistence**. If `δ̂ > 0`,
  `(x, y)` is a positive equilibrium and `γ < (1 + α ξ) (β + δ̂) / (β - δ̂)`, then `(x, y)` is
  Lyapunov stable and every solution on `[0, ∞)` with positive initial densities converges to it.

## Implementation notes

The local stability is proved by linearization. The Jacobian at a positive equilibrium `(x, y)`
has trace `x (γ - 1 - α ξ - 2 x) / (γ (1 + α ξ + x))` and determinant
`β x y (1 + α ξ - ξ) / (1 + α ξ + x)³`, which is positive since `δ̂ > 0` and `δ < β` give
`ξ < 1 + α ξ`. The field acts on `ℝ × ℝ`; `IsLocallyExponentiallyStable.of_continuousLinearEquiv`
transfers the stability of the coordinate field on `ℝ²` given by Lyapunov's indirect method
(`globalSolution_decay_of_hasFDerivAt`) back to it.

The global attraction does not go through the Poincaré–Bendixson theorem, which would need the
nonexistence of periodic orbits up to the threshold. By `rosenzweigMacArthur_reduction`, when
`δ̂ > 0` and a positive equilibrium exists, the model is, for every `ξ`, a Rosenzweig–MacArthur
model at positive densities, and for `γ ≤ 1 + α ξ + 2 x*` its global attraction is case (ii) as
listed by Cheng (1981, §1, pp. 541–542),
`Domains.Biology.Ecology.RosenzweigMacArthur.Params.tendsto_coexistenceEq`. The
threshold `(1 + α ξ) (β + δ̂) / (β - δ̂)` is at most the Hopf threshold `1 + α ξ + 2 x*` of that
Rosenzweig–MacArthur model (`coexistence_isLocallyExponentiallyStable`, part 2), so
`coexistence_globallyAsymptoticallyStable` combines that part, for the Lyapunov stability, with
`rosenzweigMacArthur_reduction` and `tendsto_coexistenceEq`, for the convergence.

`effectiveDeath`, `coexistencePest`, `coexistencePredator` and `rmParams` (the parameters of that
Rosenzweig–MacArthur model) are undocumented public definitions, and `rmParams_field` (the two
vector fields agree at pest densities above `-(1 + α ξ)`) is an undocumented public lemma.

## References

* Urvashi Verma, Aniket Banerjee and Rana D. Parshad, *T(w)o Patch or Not T(w)o Patch: A Novel
  Biocontrol Model*, Mathematical Methods in the Applied Sciences 49 (2026), 14697–14743;
  numbering of arXiv:2310.17003v2 (the version read): system (2.4) with `q₁ = 0`, Lemma 10,
  Theorem 3, Corollary 1 and Remarks 8–9 (Section 2), and Appendix 5.9.
* K.-S. Cheng, *Uniqueness of a limit cycle for a predator-prey system*, SIAM J. Math. Anal. 12
  (1981) 541–548, the version read, in the open copy at
  <https://ir.lib.nycu.edu.tw/handle/11536/5010>: §1, pp. 541–542, which lists case (ii) among the
  results of S. B. Hsu, S. P. Hubbell and
  P. Waltman, *Competing predators*, SIAM J. Appl. Math. 35 (1978) 617–625, and *A contribution to
  the theory of competing predators*, Ecol. Monogr. 48 (1978) 337–349.
-/

@[expose] public section

open Filter Topology
open MathlibExt.Analysis.ODE
open Domains.Biology.Ecology.AdditionalFoodPredatorPest

namespace Domains.Biology.Ecology.AdditionalFoodCoexistence

variable (p : Params)

-- The predator's effective death rate `δ̂ = δ - β ξ / (1 + α ξ)`: its per-capita death rate net of
-- the additional food at zero pest density.
noncomputable def effectiveDeath : ℝ := p.δ - p.β * p.ξ / (1 + p.α * p.ξ)

-- The pest density `x* = (1 + α ξ) δ̂ / (β - δ)` and predator density
-- `y* = (1 - x* / γ) (1 + α ξ + x*)` of the coexistence equilibrium, when it exists
-- (`positiveEquilibrium`).
noncomputable def coexistencePest : ℝ := (1 + p.α * p.ξ) * effectiveDeath p / (p.β - p.δ)

noncomputable def coexistencePredator : ℝ :=
  (1 - coexistencePest p / p.γ) * (1 + p.α * p.ξ + coexistencePest p)

variable {p}

private theorem D_pos : 0 < 1 + p.α * p.ξ := by
  have := p.one_le_one_add_mul
  linarith

private theorem field_fst (x y : ℝ) :
    (p.field (x, y)).1 = x * (1 - x / p.γ) - x * y / (1 + p.α * p.ξ + x) := rfl

private theorem field_snd (x y : ℝ) :
    (p.field (x, y)).2 =
      p.β * x * y / (1 + p.α * p.ξ + x) + p.β * p.ξ * y / (1 + p.α * p.ξ + x) - p.δ * y := rfl

-- `(1 + α ξ) δ̂ = δ (1 + α ξ) - β ξ`.
private theorem D_mul_effectiveDeath :
    (1 + p.α * p.ξ) * effectiveDeath p = p.δ * (1 + p.α * p.ξ) - p.β * p.ξ := by
  have hD := (D_pos (p := p)).ne'
  unfold effectiveDeath
  field_simp

/-- **Positive equilibria of the additional-food predator–pest model.** Let
`δ̂ = δ - β ξ / (1 + α ξ)`.

1. For `x, y > 0`, the field vanishes at `(x, y)` exactly when `(β - δ) x = (1 + α ξ) δ̂` and
   `y = (1 - x / γ) (1 + α ξ + x)`.
2. If `δ̂ > 0`, a positive equilibrium exists exactly when `δ < β` and
   `x* = (1 + α ξ) δ̂ / (β - δ) < γ`.
3. If `δ̂ > 0`, every positive equilibrium is `(x*, y*)` with `y* = (1 - x* / γ) (1 + α ξ + x*)`.

Source: derived here from the two nullclines, as Verma, Banerjee and Parshad do for their
comparison system (2.6) (Math. Methods Appl. Sci. 49 (2026), numbering of arXiv:2310.17003v2 (the
version read): Appendix 5.9, Eqs. (5.20)–(5.22)). -/
theorem positiveEquilibrium :
    (∀ x y : ℝ, 0 < x → 0 < y → (p.field (x, y) = 0 ↔
      (p.β - p.δ) * x = (1 + p.α * p.ξ) * effectiveDeath p ∧
        y = (1 - x / p.γ) * (1 + p.α * p.ξ + x))) ∧
    (0 < effectiveDeath p → ((∃ x y : ℝ, 0 < x ∧ 0 < y ∧ p.field (x, y) = 0) ↔
      p.δ < p.β ∧ coexistencePest p < p.γ)) ∧
    (0 < effectiveDeath p → ∀ x y : ℝ, 0 < x → 0 < y → p.field (x, y) = 0 →
      x = coexistencePest p ∧ y = coexistencePredator p) := by
  have hD := D_pos (p := p)
  have hγ := p.γ_pos
  -- the characterization of positive equilibria
  have key : ∀ x y : ℝ, 0 < x → 0 < y → (p.field (x, y) = 0 ↔
      (p.β - p.δ) * x = (1 + p.α * p.ξ) * effectiveDeath p ∧
        y = (1 - x / p.γ) * (1 + p.α * p.ξ + x)) := by
    intro x y hx hy
    have hDx : 0 < 1 + p.α * p.ξ + x := by linarith
    rw [Prod.ext_iff, field_fst, field_snd, Prod.fst_zero, Prod.snd_zero, D_mul_effectiveDeath]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have h3 : y * (p.β * (x + p.ξ) - p.δ * (1 + p.α * p.ξ + x)) = 0 := by
          field_simp at h2
          linear_combination h2
        have h4 := (mul_eq_zero.1 h3).resolve_left hy.ne'
        linear_combination h4
      · have h3 : x * ((1 - x / p.γ) * (1 + p.α * p.ξ + x) - y) = 0 := by
          field_simp at h1
          field_simp
          linear_combination h1
        have h4 := (mul_eq_zero.1 h3).resolve_left hx.ne'
        linarith
    · rintro ⟨h1, h2⟩
      constructor
      · rw [h2]
        field_simp
        ring
      · have h3 : p.β * x + p.β * p.ξ = p.δ * (1 + p.α * p.ξ + x) := by linear_combination h1
        have h4 : p.β * x * y / (1 + p.α * p.ξ + x) + p.β * p.ξ * y / (1 + p.α * p.ξ + x) =
            p.δ * y := by
          rw [← add_div, show p.β * x * y + p.β * p.ξ * y = (p.β * x + p.β * p.ξ) * y by ring, h3,
            mul_comm (p.δ * _), ← mul_assoc, mul_div_assoc, div_self hDx.ne', mul_one, mul_comm]
        linarith
  -- with `δ̂ > 0`, a positive equilibrium has `δ < β` and `x = x*`
  have forced : 0 < effectiveDeath p → ∀ x y : ℝ, 0 < x → 0 < y → p.field (x, y) = 0 →
      p.δ < p.β ∧ x = coexistencePest p ∧ y = coexistencePredator p := by
    intro hδ x y hx hy hE
    obtain ⟨h1, h2⟩ := (key x y hx hy).1 hE
    have hpos : 0 < (p.β - p.δ) * x := by rw [h1]; positivity
    have hβδ : 0 < p.β - p.δ := pos_of_mul_pos_left hpos hx.le
    have hx' : x = coexistencePest p := by
      rw [coexistencePest, eq_div_iff hβδ.ne']
      linear_combination h1
    exact ⟨by linarith, hx', by rw [h2, coexistencePredator, ← hx']⟩
  refine ⟨key, fun hδ => ⟨fun ⟨x, y, hx, hy, hE⟩ => ?_, fun ⟨hβδ, hlt⟩ => ?_⟩,
    fun hδ x y hx hy hE => (forced hδ x y hx hy hE).2⟩
  · obtain ⟨hβδ, rfl, rfl⟩ := forced hδ x y hx hy hE
    refine ⟨hβδ, ?_⟩
    by_contra hge
    have : coexistencePredator p ≤ 0 := by
      rw [coexistencePredator]
      have h1 : 1 - coexistencePest p / p.γ ≤ 0 := by
        rw [sub_nonpos, one_le_div hγ]
        exact not_lt.1 hge
      exact mul_nonpos_of_nonpos_of_nonneg h1 (by linarith)
    linarith
  · have hx : 0 < coexistencePest p :=
      div_pos (mul_pos hD hδ) (sub_pos.2 hβδ)
    have hy : 0 < coexistencePredator p := by
      rw [coexistencePredator]
      have h1 : 0 < 1 - coexistencePest p / p.γ := by
        rw [sub_pos, div_lt_one hγ]
        exact hlt
      exact mul_pos h1 (by linarith)
    refine ⟨coexistencePest p, coexistencePredator p, hx, hy, (key _ _ hx hy).2 ⟨?_, rfl⟩⟩
    rw [coexistencePest, mul_div_cancel₀ _ (sub_pos.2 hβδ).ne']

/-- **What `δ̂ > 0` and a positive equilibrium force in the additional-food predator–pest model.**
Let `δ̂ = δ - β ξ / (1 + α ξ)`.

1. If `δ̂ > 0` and the field vanishes at some `(x, y)` with `x, y > 0`, then `δ < β` and
   `δ̂ ≤ δ`, with `δ̂ < δ` exactly when `ξ > 0`.
2. A positive equilibrium alone does not give `δ̂ > 0`: for `γ = 10`, `β = 1/2`, `δ = 1`,
   `α = 1/10` and `ξ = 10`, the field vanishes at `(6, 16/5)` while `δ̂ = -3/2`.

The source's version: Verma, Banerjee and Parshad write that a positive interior equilibrium gives
`δ̂ > 0` (Remark 9); part 2 shows that it does not.

Source: derived here; compare Verma, Banerjee and Parshad, Math. Methods Appl. Sci. 49 (2026),
numbering of arXiv:2310.17003v2 (the version read): Section 2.4, Remark 9. The equilibrium of
part 2 is the one of `AdditionalFoodPredatorPest.infiniteTime_blowUp`, part 3. -/
theorem coexistence_forces :
    (∀ p : Params, 0 < effectiveDeath p → (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ p.field (x, y) = 0) →
      p.δ < p.β ∧ effectiveDeath p ≤ p.δ ∧ (effectiveDeath p < p.δ ↔ 0 < p.ξ)) ∧
    (∀ p : Params, p.γ = 10 → p.β = 1 / 2 → p.δ = 1 → p.α = 1 / 10 → p.ξ = 10 →
      p.field (6, 16 / 5) = 0 ∧ effectiveDeath p = -3 / 2) := by
  refine ⟨fun p hδ hE => ⟨(positiveEquilibrium.2.1 hδ).1 hE |>.1, ?_, ?_⟩, fun p hγ hβ hδ hα hξ =>
    ⟨?_, ?_⟩⟩
  · have := div_nonneg (mul_nonneg p.β_pos.le p.ξ_nonneg) (D_pos (p := p)).le
    unfold effectiveDeath
    linarith
  · have hD := D_pos (p := p)
    unfold effectiveDeath
    constructor
    · intro h
      have hq : 0 < p.β * p.ξ / (1 + p.α * p.ξ) := by linarith
      rcases p.ξ_nonneg.lt_or_eq with hξ | hξ
      · exact hξ
      · rw [← hξ, mul_zero, zero_div] at hq
        exact absurd hq (lt_irrefl 0)
    · intro hξ
      have : 0 < p.β * p.ξ / (1 + p.α * p.ξ) := div_pos (mul_pos p.β_pos hξ) hD
      linarith
  · rw [← Prod.mk_zero_zero]
    exact (infiniteTime_blowUp.2.2 p hγ hβ hδ hα hξ).2.2.2.1
  · rw [effectiveDeath, hβ, hδ, hα, hξ]
    norm_num

/-- **The threshold of the additional-food predator–pest model improves `γ < 1 + α ξ`.** Let
`δ̂ = δ - β ξ / (1 + α ξ)` with `0 < δ̂ < β`. Then `(β + δ̂) / (β - δ̂) > 1`, so
`1 + α ξ < (1 + α ξ) (β + δ̂) / (β - δ̂)`: every carrying capacity `γ < 1 + α ξ` satisfies
`γ < (1 + α ξ) (β + δ̂) / (β - δ̂)`, and so does every `γ` between the two bounds.

The source's version: Verma, Banerjee and Parshad make this comparison for additional food of
quality `1 / α`.

Source: Verma, Banerjee and Parshad, Math. Methods Appl. Sci. 49 (2026), numbering of
arXiv:2310.17003v2 (the version read): Section 2.4, Remark 9, with the classical condition
`γ < 1 + α ξ` of Srinivasu, Prasad and Venkatesulu as quoted in Remark 8. -/
theorem threshold_gt (h₀ : 0 < effectiveDeath p) (h₁ : effectiveDeath p < p.β) :
    1 < (p.β + effectiveDeath p) / (p.β - effectiveDeath p) ∧
      1 + p.α * p.ξ < (1 + p.α * p.ξ) * (p.β + effectiveDeath p) / (p.β - effectiveDeath p) := by
  have hpos : 0 < p.β - effectiveDeath p := by linarith
  have h2 : 1 < (p.β + effectiveDeath p) / (p.β - effectiveDeath p) := by
    rw [one_lt_div hpos]
    linarith
  refine ⟨h2, ?_⟩
  rw [mul_div_assoc]
  exact lt_mul_of_one_lt_right (D_pos (p := p)) h2

/-! ### Local stability of the coexistence equilibrium -/

-- The Jacobian matrix of the field at `(x, y)`, with `D = 1 + α ξ`:
-- `[[1 - 2 x / γ - y D / (D + x)², -x / (D + x)],`
-- ` [β y (D - ξ) / (D + x)², β (x + ξ) / (D + x) - δ]]`.
private noncomputable def jac (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - 2 * x / p.γ - y * (1 + p.α * p.ξ) / (1 + p.α * p.ξ + x) ^ 2,
      -(x / (1 + p.α * p.ξ + x));
    p.β * y * (1 + p.α * p.ξ - p.ξ) / (1 + p.α * p.ξ + x) ^ 2,
      p.β * (x + p.ξ) / (1 + p.α * p.ξ + x) - p.δ]

-- The field in the coordinates of `ℝ²`.
private noncomputable def coordField (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
    (p.field (ContinuousLinearEquiv.finTwoArrow ℝ ℝ v))

private theorem coordField_apply (v : Fin 2 → ℝ) :
    coordField (p := p) v = ![(p.field (v 0, v 1)).1, (p.field (v 0, v 1)).2] := by
  simp [coordField]

private theorem hasFDerivAt_coordField {x y : ℝ} (hD : 1 + p.α * p.ξ + x ≠ 0) :
    HasFDerivAt (coordField (p := p))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jac (p := p) x y))) ![x, y] := by
  have hX := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (![x, y] : Fin 2 → ℝ)
  have hY := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (![x, y] : Fin 2 → ℝ)
  have hDen := hX.const_add (1 + p.α * p.ξ)
  have hD' : 1 + p.α * p.ξ + (![x, y] : Fin 2 → ℝ) 0 ≠ 0 := by simpa using hD
  have hInv := (hasFDerivAt_inv hD').comp (![x, y] : Fin 2 → ℝ) hDen
  have heq : coordField (p := p) = fun v : Fin 2 → ℝ =>
      ![v 0 * (1 - v 0 * p.γ⁻¹) - v 0 * v 1 * (1 + p.α * p.ξ + v 0)⁻¹,
        p.β * v 0 * v 1 * (1 + p.α * p.ξ + v 0)⁻¹ + p.β * p.ξ * v 1 * (1 + p.α * p.ξ + v 0)⁻¹ -
          p.δ * v 1] := by
    funext v
    rw [coordField_apply, field_fst, field_snd]
    simp only [div_eq_mul_inv]
  rw [heq]
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    refine ((hX.fun_mul ((hX.mul_const p.γ⁻¹).const_sub 1)).fun_sub
      ((hX.fun_mul hY).fun_mul hInv)).congr_fderiv ?_
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, jac]
    field_simp
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    refine (((((hX.const_mul p.β).fun_mul hY).fun_mul hInv).fun_add
      ((hY.const_mul (p.β * p.ξ)).fun_mul hInv)).fun_sub (hY.const_mul p.δ)).congr_fderiv ?_
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, jac]
    field_simp
    ring

/-- **Local stability of coexistence in the additional-food predator–pest model.** Let
`δ̂ = δ - β ξ / (1 + α ξ) > 0` and let `(x, y)` be a positive equilibrium.

1. If `γ < 1 + α ξ + 2 x`, then `(x, y)` is locally exponentially stable: solutions on `[0, ∞)`
   that start close enough to it approach it exponentially fast.
2. If `γ < (1 + α ξ) (β + δ̂) / (β - δ̂)`, the threshold of the global theorem, then
   `γ < 1 + α ξ + 2 x`, so `(x, y)` is locally exponentially stable, and it is Lyapunov stable.

The source's version: Verma, Banerjee and Parshad state the local stability condition
`γ < (1 + α ξ) (β + δ̂) / (β - δ̂)` for their comparison system (2.6), whose equilibrium has pest
density `(1 + α ξ) δ̂ / (β - δ̂)` (Lemma 10), and global asymptotic stability for system (2.4)
under the same condition (Theorem 3, Corollary 1), which fails without `δ̂ > 0`.

Source: derived here by linearization, with the planar Routh–Hurwitz criterion; compare
Verma, Banerjee and Parshad, Math. Methods Appl. Sci. 49 (2026), numbering of arXiv:2310.17003v2
(the version read): Section 2.3, Lemma 10 and Theorem 3. -/
theorem coexistence_isLocallyExponentiallyStable (hδ : 0 < effectiveDeath p) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hE : p.field (x, y) = 0) :
    (p.γ < 1 + p.α * p.ξ + 2 * x → IsLocallyExponentiallyStable p.field (x, y)) ∧
      (p.γ < (1 + p.α * p.ξ) * (p.β + effectiveDeath p) / (p.β - effectiveDeath p) →
        p.γ < 1 + p.α * p.ξ + 2 * x ∧ IsLocallyExponentiallyStable p.field (x, y) ∧
          IsLyapunovStable p.field (x, y)) := by
  have hD := D_pos (p := p)
  have hγ := p.γ_pos
  have hβ := p.β_pos
  obtain ⟨h1, h2⟩ := (positiveEquilibrium.1 x y hx hy).1 hE
  have hβδ : p.δ < p.β := (coexistence_forces.1 p hδ ⟨x, y, hx, hy, hE⟩).1
  have hδle : effectiveDeath p ≤ p.δ := (coexistence_forces.1 p hδ ⟨x, y, hx, hy, hE⟩).2.1
  have hDx : 0 < 1 + p.α * p.ξ + x := by linarith
  -- `ξ < 1 + α ξ`, so the predator's growth rate increases with the pest density
  have hξD : p.ξ < 1 + p.α * p.ξ := by
    have h3 := D_mul_effectiveDeath (p := p)
    have h4 : 0 < (1 + p.α * p.ξ) * effectiveDeath p := mul_pos hD hδ
    nlinarith
  have hstab : p.γ < 1 + p.α * p.ξ + 2 * x → IsLocallyExponentiallyStable p.field (x, y) := by
    intro hγx
    refine IsLocallyExponentiallyStable.of_continuousLinearEquiv
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) ?_
    have hxs : (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x, y) = ![x, y] := by simp
    rw [hxs]
    have hzero : coordField (p := p) ![x, y] = 0 := by
      rw [coordField_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hE]
      funext i
      fin_cases i <;> rfl
    refine LinearizedStability.globalSolution_decay_of_hasFDerivAt hzero
      (hasFDerivAt_coordField hDx.ne') ?_
    rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos,
      Matrix.trace_fin_two, Matrix.det_fin_two]
    -- the entries at the equilibrium
    have e00 : jac (p := p) x y 0 0 =
        x * (p.γ - (1 + p.α * p.ξ) - 2 * x) / (p.γ * (1 + p.α * p.ξ + x)) := by
      simp only [jac, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      rw [h2]
      field_simp
      ring
    have e11 : jac (p := p) x y 1 1 = 0 := by
      simp only [jac, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one]
      have h3 : p.β * (x + p.ξ) = p.δ * (1 + p.α * p.ξ + x) := by
        have := D_mul_effectiveDeath (p := p)
        linear_combination h1 + this
      rw [h3, mul_div_cancel_right₀ _ hDx.ne', sub_self]
    have e01 : jac (p := p) x y 0 1 = -(x / (1 + p.α * p.ξ + x)) := by
      simp [jac]
    have e10 : jac (p := p) x y 1 0 =
        p.β * y * (1 + p.α * p.ξ - p.ξ) / (1 + p.α * p.ξ + x) ^ 2 := by
      simp [jac]
    rw [e00, e11, e01, e10]
    constructor
    · have hnum : x * (p.γ - (1 + p.α * p.ξ) - 2 * x) < 0 :=
        mul_neg_of_pos_of_neg hx (by linarith)
      have : x * (p.γ - (1 + p.α * p.ξ) - 2 * x) / (p.γ * (1 + p.α * p.ξ + x)) < 0 :=
        div_neg_of_neg_of_pos hnum (mul_pos hγ hDx)
      linarith
    · have hq1 : 0 < x / (1 + p.α * p.ξ + x) := div_pos hx hDx
      have hq2 : 0 < p.β * y * (1 + p.α * p.ξ - p.ξ) / (1 + p.α * p.ξ + x) ^ 2 :=
        div_pos (mul_pos (mul_pos hβ hy) (by linarith)) (by positivity)
      nlinarith
  refine ⟨hstab, fun hγt => ?_⟩
  -- the threshold `(1 + α ξ) (β + δ̂) / (β - δ̂)` is at most `1 + α ξ + 2 x`
  have hpos : 0 < p.β - effectiveDeath p := by linarith
  have hthr : (1 + p.α * p.ξ) * (p.β + effectiveDeath p) / (p.β - effectiveDeath p) ≤
      1 + p.α * p.ξ + 2 * x := by
    rw [div_le_iff₀ hpos]
    have h3 : (1 + p.α * p.ξ) * effectiveDeath p ≤ (p.β - effectiveDeath p) * x := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_right (by linarith) hx.le
    nlinarith
  have hγx : p.γ < 1 + p.α * p.ξ + 2 * x := hγt.trans_le hthr
  have hles := hstab hγx
  exact ⟨hγx, hles, hles.isLyapunovStable⟩

/-! ### Reduction to the Rosenzweig–MacArthur model -/

-- The parameters of the Rosenzweig–MacArthur model that agrees with the additional-food model at
-- positive densities, for `δ < β` and `δ̂ > 0`: prey growth rate `1`, carrying capacity `γ`,
-- maximal rate and yield `β - δ + δ̂`, half-saturation constant `1 + α ξ` and death rate `δ̂`.
noncomputable def rmParams (p : Params) (hβδ : p.δ < p.β) (hδ : 0 < effectiveDeath p) :
    RosenzweigMacArthur.Params where
  γ := 1
  K := p.γ
  m := p.β - p.δ + effectiveDeath p
  a := 1 + p.α * p.ξ
  y := p.β - p.δ + effectiveDeath p
  D₀ := effectiveDeath p
  γ_pos := one_pos
  K_pos := p.γ_pos
  m_pos := by linarith
  a_pos := by have := p.one_le_one_add_mul; linarith
  y_pos := by linarith
  D₀_pos := hδ

-- The vector fields of the two models agree at every state whose pest density exceeds
-- `-(1 + α ξ)`. At pest density `-(1 + α ξ)` both quotients are read as `0`, and the predator
-- components are `-δ̂ v` and `-δ v`, which differ when `ξ > 0`.
theorem rmParams_field (hβδ : p.δ < p.β) (hδ : 0 < effectiveDeath p) {w : ℝ × ℝ}
    (hw : -(1 + p.α * p.ξ) < w.1) : (rmParams p hβδ hδ).field w = p.field w := by
  have hD := (D_pos (p := p)).ne'
  have hDw : 1 + p.α * p.ξ + w.1 ≠ 0 := by linarith
  have hm : p.β - p.δ + effectiveDeath p ≠ 0 := by linarith
  refine Prod.ext ?_ ?_
  · change 1 * w.1 * (1 - w.1 / p.γ) -
        (p.β - p.δ + effectiveDeath p) / (p.β - p.δ + effectiveDeath p) * w.2 * w.1 /
          (1 + p.α * p.ξ + w.1) =
      w.1 * (1 - w.1 / p.γ) - w.1 * w.2 / (1 + p.α * p.ξ + w.1)
    rw [div_self hm]
    ring
  · change w.2 * ((p.β - p.δ + effectiveDeath p) * w.1 / (1 + p.α * p.ξ + w.1) -
        effectiveDeath p) =
      p.β * w.1 * w.2 / (1 + p.α * p.ξ + w.1) + p.β * p.ξ * w.2 / (1 + p.α * p.ξ + w.1) -
        p.δ * w.2
    have hinv : (1 + p.α * p.ξ + w.1) * (1 + p.α * p.ξ + w.1)⁻¹ = 1 := mul_inv_cancel₀ hDw
    have hE := D_mul_effectiveDeath (p := p)
    linear_combination (-(w.2 * (p.δ - effectiveDeath p))) * hinv +
      (-(w.2 * (1 + p.α * p.ξ + w.1)⁻¹)) * hE

/-- **Reduction of the additional-food predator–pest model to the Rosenzweig–MacArthur model.**
Let `δ̂ = δ - β ξ / (1 + α ξ) > 0`, `δ < β` and `x* = (1 + α ξ) δ̂ / (β - δ) < γ`, so that the
positive coexistence equilibrium is `(x*, y*)` with `y* = (1 - x* / γ) (1 + α ξ + x*)`, and let
`γ ≤ 1 + α ξ + 2 x*`. Consider the Rosenzweig–MacArthur model for a prey `S` and a predator `P`,
`S' = r S (1 - S / K) - (m / Y) P S / (a + S)`, `P' = P (m S / (a + S) - D₀)`, with prey growth
rate `r = 1`, carrying capacity `K = γ`, maximal rate and yield `m = Y = β - δ + δ̂`,
half-saturation constant `a = 1 + α ξ` and death rate `D₀ = δ̂`, all positive. Then:

1. its vector field agrees with that of the additional-food model at every state whose pest
   density exceeds `-(1 + α ξ)`;
2. `m > D₀` and `λ < K ≤ a + 2 λ`, where `λ = a / (m / D₀ - 1) = x*`;
3. its coexistence equilibrium `(λ, (r Y / m) (1 - λ / K) (a + λ))` is `(x*, y*)`;
4. if every solution of this Rosenzweig–MacArthur model with positive initial densities converges
   to its coexistence equilibrium, as case (ii) listed by Cheng states under the conditions of
   part 2, then every solution of the additional-food model on `[0, ∞)` with positive initial
   densities converges to `(x*, y*)`.

The threshold `γ < (1 + α ξ) (β + δ̂) / (β - δ̂)` of Verma, Banerjee and Parshad implies
`γ ≤ 1 + α ξ + 2 x*` (`coexistence_isLocallyExponentiallyStable`).

Source: derived here. Verma, Banerjee and Parshad compare the model with Rosenzweig–MacArthur
models that bound its predator equation (Math. Methods Appl. Sci. 49 (2026), numbering of
arXiv:2310.17003v2 (the version read): Section 2.3, systems (2.5)–(2.6) and (2.10)–(2.11)); case
(ii) is listed, among the results of Hsu, Hubbell and Waltman, in K.-S. Cheng,
"Uniqueness of a limit cycle for a predator-prey system", SIAM J. Math. Anal. 12 (1981) 541–548,
§1, pp. 541–542. -/
theorem rosenzweigMacArthur_reduction (hδ : 0 < effectiveDeath p) (hβδ : p.δ < p.β)
    (hlt : coexistencePest p < p.γ) (hγ : p.γ ≤ 1 + p.α * p.ξ + 2 * coexistencePest p) :
    let q := rmParams p hβδ hδ
    (∀ w : ℝ × ℝ, -(1 + p.α * p.ξ) < w.1 → q.field w = p.field w) ∧
      q.D₀ < q.m ∧ q.lam < q.K ∧ q.K ≤ q.a + 2 * q.lam ∧
      q.coexistenceEq = (coexistencePest p, coexistencePredator p) ∧
      ((∀ z : ℝ → ℝ × ℝ, q.IsSolution z → 0 < (z 0).1 → 0 < (z 0).2 →
          Tendsto z atTop (𝓝 q.coexistenceEq)) →
        ∀ z : ℝ → ℝ × ℝ, p.IsSolution z → 0 < (z 0).1 → 0 < (z 0).2 →
          Tendsto z atTop (𝓝 (coexistencePest p, coexistencePredator p))) := by
  intro q
  have hD := D_pos (p := p)
  have hm : 0 < p.β - p.δ + effectiveDeath p := by linarith
  have hβδ' : 0 < p.β - p.δ := by linarith
  have hlam : q.lam = coexistencePest p := by
    change (1 + p.α * p.ξ) / ((p.β - p.δ + effectiveDeath p) / effectiveDeath p - 1) =
      (1 + p.α * p.ξ) * effectiveDeath p / (p.β - p.δ)
    have h1 : (p.β - p.δ + effectiveDeath p) / effectiveDeath p - 1 =
        (p.β - p.δ) / effectiveDeath p := by
      field_simp
      ring
    rw [h1, div_div_eq_mul_div]
  have hcoex : q.coexistenceEq = (coexistencePest p, coexistencePredator p) := by
    refine Prod.ext hlam ?_
    change 1 * (p.β - p.δ + effectiveDeath p) / (p.β - p.δ + effectiveDeath p) *
        (1 - q.lam / p.γ) * (1 + p.α * p.ξ + q.lam) = coexistencePredator p
    rw [one_mul, div_self hm.ne', one_mul, hlam, coexistencePredator]
  refine ⟨fun w hw => rmParams_field hβδ hδ hw,
    by change effectiveDeath p < p.β - p.δ + effectiveDeath p; linarith,
    by rw [hlam]; exact hlt, by rw [hlam]; exact hγ, hcoex, fun hRM z hz h₁ h₂ => ?_⟩
  have hzq : q.IsSolution z := by
    intro t ht
    have hpos := hz.fst_pos h₁ ht
    rw [rmParams_field hβδ hδ (by linarith : -(1 + p.α * p.ξ) < (z t).1)]
    exact hz t ht
  rw [← hcoex]
  exact hRM z hzq h₁ h₂

/-! ### Global stability of the coexistence equilibrium -/

/-- **Global stability of coexistence in the additional-food predator–pest model.** Let
`δ̂ = δ - β ξ / (1 + α ξ)`. Suppose that `δ̂ > 0`, that `(x, y)` is a positive equilibrium
(`x, y > 0` and the field vanishes at `(x, y)`), and that
`γ < (1 + α ξ) (β + δ̂) / (β - δ̂)`. Then `(x, y)` is globally asymptotically stable for positive
initial data: it is Lyapunov stable, and every solution on `[0, ∞)` with `x(0) > 0` and
`y(0) > 0` converges to it.

The source's version: for additional food of quality `1 / α`, Verma, Banerjee and Parshad state
that the solution `(x, y)` is globally asymptotically stable under
`γ < (1 + α ξ) (β + δ̂) / (β - δ̂)` alone (Corollary 1), without assuming `δ̂ > 0` or that a
positive equilibrium exists. That version fails without `δ̂ > 0`: when
`δ̂ < 0` and `δ < β`, every solution with positive initial densities has `y(t) → ∞` (part 1 of
`Domains.Biology.Ecology.AdditionalFoodPredatorPest.infiniteTime_blowUp`); for instance `γ = 1/2`,
`β = 1`, `δ = 1/2`, `α = 1/2` and `ξ = 2` give `δ̂ = -1/2` and the threshold `2/3 > γ`.

Source: U. Verma, A. Banerjee and R. D. Parshad, "T(w)o Patch or Not T(w)o Patch: A Novel
Biocontrol Model", Mathematical Methods in the Applied Sciences 49 (2026), 14697–14743, numbering
of arXiv:2310.17003v2 (the version read): Section 2.3, Theorem 3 with `q₁ = 0`, and Section 2.4,
Corollary 1. The proof is derived here: the Lyapunov stability comes from the linearization at
the equilibrium, and, by an exact change of parameters, the model is at positive densities a
Rosenzweig–MacArthur model whose hypotheses give case (ii) as listed by K.-S. Cheng, "Uniqueness of
a limit cycle for a predator-prey system", SIAM J. Math. Anal. 12 (1981) 541–548, §1,
pp. 541–542, among the
results of S. B. Hsu, S. P. Hubbell and P. Waltman, "Competing predators", SIAM J. Appl. Math. 35
(1978) 617–625, and "A contribution to the theory of competing predators", Ecol. Monogr. 48 (1978)
337–349. -/
theorem coexistence_globallyAsymptoticallyStable (p : Params)
    (hδ : 0 < effectiveDeath p) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hE : p.field (x, y) = 0)
    (hγ : p.γ < (1 + p.α * p.ξ) * (p.β + effectiveDeath p) / (p.β - effectiveDeath p)) :
    IsLyapunovStable p.field (x, y) ∧
      ∀ z : ℝ → ℝ × ℝ, p.IsSolution z → 0 < (z 0).1 → 0 < (z 0).2 →
        Tendsto z atTop (𝓝 (x, y)) := by
  obtain ⟨hγx, -, hLS⟩ := (coexistence_isLocallyExponentiallyStable hδ hx hy hE).2 hγ
  have hβδ : p.δ < p.β := (coexistence_forces.1 p hδ ⟨x, y, hx, hy, hE⟩).1
  have hlt : coexistencePest p < p.γ := ((positiveEquilibrium.2.1 hδ).1 ⟨x, y, hx, hy, hE⟩).2
  obtain ⟨rfl, rfl⟩ := positiveEquilibrium.2.2 hδ x y hx hy hE
  obtain ⟨-, hm, h₁, h₂, -, hred⟩ := rosenzweigMacArthur_reduction hδ hβδ hlt hγx.le
  exact ⟨hLS, hred ((rmParams p hβδ hδ).tendsto_coexistenceEq hm h₁ h₂).2.2⟩

end Domains.Biology.Ecology.AdditionalFoodCoexistence
