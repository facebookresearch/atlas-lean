/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bulk and shear moduli from Young's modulus and Poisson's ratio

For positive Young's modulus and Poisson's ratio strictly between `-1` and `1/2`,
orthogonally invariant generalized Hooke's law determines the hydrostatic, shear, and
uniaxial-strain responses. The bulk and shear moduli determine unique admissible elastic
parameters, and diverge at their respective one-sided endpoints.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Sections 38-1 and 38-2, Eqs. (38.6)–(38.20), and
Section 39-2.
-/

open Filter Topology Matrix

namespace MathlibExt.Physics

private theorem recover_parameters {Y σ : ℝ} (hY : 0 < Y) (hσ₁ : -1 < σ)
    (hσ₂ : σ < 1 / 2) :
    let K := Y / (3 * (1 - 2 * σ))
    let μ := Y / (2 * (1 + σ))
    Y = 9 * K * μ / (3 * K + μ) ∧ σ = (3 * K - 2 * μ) / (2 * (3 * K + μ)) := by
  have ha : 0 < 1 - 2 * σ := by linarith
  have hb : 0 < 1 + σ := by linarith
  have hn : 1 - σ * 2 ≠ 0 := by linarith
  have hK : 0 < Y / (3 * (1 - 2 * σ)) := div_pos hY (by positivity)
  have hμ : 0 < Y / (2 * (1 + σ)) := div_pos hY (by positivity)
  have hd : 0 < 3 * (Y / (3 * (1 - 2 * σ))) + Y / (2 * (1 + σ)) := by positivity
  dsimp
  constructor
  · apply (eq_div_iff (ne_of_gt hd)).2
    field_simp [ne_of_gt ha, ne_of_gt hb, hn]
    ring
  · apply (eq_div_iff (ne_of_gt (mul_pos (by norm_num) hd))).2
    field_simp [ne_of_gt ha, ne_of_gt hb, hn]
    ring

/-- For an isotropic linear elastic solid with Young's modulus `Y > 0` and Poisson's ratio
`-1 < σ < 1/2`, let `strain` send a (symmetric, tension-positive) stress matrix to its strain
matrix, with the principal axes of strain equal to those of stress: for every orthogonal `Q`
(`Qᵀ * Q = 1`) and principal stresses `s`, the stress `Q * diagonal s * Qᵀ` has strain
`Q * diagonal ε * Qᵀ`, where `ε i = (s i - σ * (s j + s k)) / Y` for the two other indices `j`, `k`
(written `∑ j, s j - s i` for their sum). The matrices are `3 × 3` over `ℝ`, indexed by `Fin 3`
in the order `x, y, z`. Let `K = Y / (3 * (1 - 2 * σ))` and `μ = Y / (2 * (1 + σ))`. Then:

1. `K > 0` and `μ > 0`, and every hydrostatic stress `-P • 1`, `P : ℝ`, has volume strain
   `trace (strain (-P • 1)) = -P / K`.
2. Every pure shear stress `g`, with `S 0 1 = S 1 0 = g` and all other components zero, has shear
   angle `θ = 2 * strain S 0 1` with `g = μ * θ`.
3. For principal stresses `s₁ s₂ s₃` whose principal strains satisfy `ε₂ = ε₃ = 0` (uniaxial
   strain), `s₂ = s₃ = σ / (1 - σ) * s₁` and
   `s₁ = (1 - σ) * Y / ((1 + σ) * (1 - 2 * σ)) * ε₁`.
4. Conversely `Y = 9 * K * μ / (3 * K + μ)` and `σ = (3 * K - 2 * μ) / (2 * (3 * K + μ))`, and every
   pair of positive reals `K, μ` is the pair of moduli of exactly one `(Y, σ)` with `Y > 0` and
   `-1 < σ < 1/2`.
5. At the ends of the range the law degenerates: for fixed `Y > 0`, `K` tends to infinity as
   `σ → 1/2` from below, and `μ` tends to infinity as `σ → -1` from above.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Sections 38-1 and 38-2, Eqs. (38.6)–(38.20), and
Section 39-2. -/
public theorem isotropic_elastic_moduli {Y σ : ℝ} (hY : 0 < Y) (hσ₁ : -1 < σ)
    (hσ₂ : σ < 1 / 2) (strain : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hHooke : ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ), Qᵀ * Q = 1 →
      strain (Q * diagonal s * Qᵀ) =
        Q * diagonal (fun i => (s i - σ * (∑ j, s j - s i)) / Y) * Qᵀ) :
    let K := Y / (3 * (1 - 2 * σ))
    let μ := Y / (2 * (1 + σ))
    (0 < K ∧ 0 < μ ∧ ∀ P : ℝ, trace (strain ((-P) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) = -P / K) ∧
    (∀ g : ℝ, g = μ * (2 * strain !![0, g, 0; g, 0, 0; 0, 0, 0] 0 1)) ∧
    (∀ s₁ s₂ s₃ : ℝ, strain (diagonal ![s₁, s₂, s₃]) 1 1 = 0 →
      strain (diagonal ![s₁, s₂, s₃]) 2 2 = 0 →
      s₂ = σ / (1 - σ) * s₁ ∧ s₃ = σ / (1 - σ) * s₁ ∧
      s₁ = (1 - σ) * Y / ((1 + σ) * (1 - 2 * σ)) * strain (diagonal ![s₁, s₂, s₃]) 0 0) ∧
    (Y = 9 * K * μ / (3 * K + μ) ∧ σ = (3 * K - 2 * μ) / (2 * (3 * K + μ))) ∧
    (∀ K' μ' : ℝ, 0 < K' → 0 < μ' → ∃! p : ℝ × ℝ, 0 < p.1 ∧ -1 < p.2 ∧ p.2 < 1 / 2 ∧
      p.1 / (3 * (1 - 2 * p.2)) = K' ∧ p.1 / (2 * (1 + p.2)) = μ') ∧
    Tendsto (fun τ : ℝ => Y / (3 * (1 - 2 * τ))) (𝓝[<] (1 / 2)) atTop ∧
    Tendsto (fun τ : ℝ => Y / (2 * (1 + τ))) (𝓝[>] (-1)) atTop
    := by
  have hYn : Y ≠ 0 := ne_of_gt hY
  have ha : 0 < 1 - 2 * σ := by linarith
  have hb : 0 < 1 + σ := by linarith
  have hn : 1 - σ * 2 ≠ 0 := by linarith
  have hc : 0 < 1 - σ := by linarith
  have hdiag (s : Fin 3 → ℝ) :
      strain (diagonal s) = diagonal (fun i => (s i - σ * (∑ j, s j - s i)) / Y) := by
    simpa using hHooke 1 s (by simp)
  dsimp
  refine ⟨⟨div_pos hY (by positivity), div_pos hY (by positivity), ?_⟩,
    ?_, ?_, recover_parameters hY hσ₁ hσ₂, ?_, ?_, ?_⟩
  · intro P
    have he : (-P) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = diagonal (fun _ => -P) := by
      ext i j
      simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [he, hdiag, Matrix.trace_diagonal]
    simp
    field_simp
    ring
  · intro g
    let a : ℝ := Real.sqrt (1 / 2)
    have ha₂ : a ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    let Q : Matrix (Fin 3) (Fin 3) ℝ := !![a, a, 0; a, -a, 0; 0, 0, 1]
    have hQ : Qᵀ * Q = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.mul_apply, Fin.sum_univ_succ] <;>
        nlinarith [ha₂]
    have hS : Q * diagonal ![g, -g, 0] * Qᵀ = !![0, g, 0; g, 0, 0; 0, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;>
        ring_nf <;> norm_num [ha₂] <;> ring
    have he' : strain !![0, g, 0; g, 0, 0; 0, 0, 0] 0 1 = (1 + σ) * g / Y := by
      rw [← hS, hHooke Q ![g, -g, 0] hQ]
      simp [Q, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
      field_simp
      ring_nf
      rw [ha₂]
      ring
    rw [he']
    field_simp
  · intro s₁ s₂ s₃ h₂ h₃
    rw [hdiag] at h₂ h₃ ⊢
    simp only [Fin.sum_univ_succ, Fin.isValue, cons_val_zero, cons_val_succ, Finset.univ_unique,
      Fin.default_eq_zero, cons_val_fin_one, Finset.sum_const, Finset.card_singleton, one_smul,
      diagonal_apply_eq, cons_val_one, div_eq_zero_iff, cons_val, add_sub_cancel_left] at h₂ h₃ ⊢
    have e₂ : s₂ - σ * (s₁ + s₃) = 0 := by
      have hz := h₂.resolve_right hYn
      nlinarith [hz]
    have e₃ : s₃ - σ * (s₁ + s₂) = 0 := by
      have hz := h₃.resolve_right hYn
      nlinarith [hz]
    have heq : s₂ = s₃ := by
      have hz : (1 + σ) * (s₂ - s₃) = 0 := by nlinarith [e₂, e₃]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hb))
    have hs₂ : s₂ = σ / (1 - σ) * s₁ := by
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff (ne_of_gt hc)).2
      nlinarith [e₂, heq]
    refine ⟨hs₂, heq ▸ hs₂, ?_⟩
    rw [← heq, hs₂]
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hc, hYn, hn]
    ring
  · intro K μ hK hμ
    let d := 3 * K + μ
    have hd : 0 < d := by dsimp [d]; positivity
    let Y' := 9 * K * μ / d
    let σ' := (3 * K - 2 * μ) / (2 * d)
    have hY' : 0 < Y' := div_pos (by positivity) hd
    have hσ'₁ : -1 < σ' := by
      dsimp [σ']
      apply (lt_div_iff₀ (by positivity : 0 < 2 * d)).2
      dsimp [d]
      linarith
    have hσ'₂ : σ' < 1 / 2 := by
      dsimp [σ']
      apply (div_lt_iff₀ (by positivity : 0 < 2 * d)).2
      dsimp [d]
      linarith
    have hbulk : 1 - 2 * σ' = 3 * μ / d := by
      dsimp [σ', d]
      field_simp
      ring
    have hshear : 1 + σ' = 9 * K / (2 * d) := by
      dsimp [σ', d]
      field_simp
      ring
    have hK' : Y' / (3 * (1 - 2 * σ')) = K := by
      rw [hbulk]
      dsimp [Y']
      field_simp
      ring
    have hμ' : Y' / (2 * (1 + σ')) = μ := by
      rw [hshear]
      dsimp [Y']
      field_simp
    refine ⟨(Y', σ'), ⟨hY', hσ'₁, hσ'₂, hK', hμ'⟩, ?_⟩
    rintro ⟨y, s⟩ ⟨hy, hs₁, hs₂, hk, hm⟩
    have hi := recover_parameters hy hs₁ hs₂
    dsimp at hi
    rw [hk, hm] at hi
    exact Prod.ext hi.1 hi.2
  · have ht : Tendsto (fun τ : ℝ => 3 * (1 - 2 * τ)) (𝓝[<] (1 / 2)) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.2
      constructor
      · have hid : Tendsto (fun τ : ℝ => τ) (𝓝[<] (1 / 2)) (𝓝 (1 / 2)) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using ((tendsto_const_nhds.sub (hid.const_mul 2)).const_mul 3 :
          Tendsto (fun τ : ℝ => 3 * (1 - 2 * τ)) (𝓝[<] (1 / 2)) (𝓝 (3 * (1 - 2 * (1 / 2)))))
      · filter_upwards [eventually_mem_nhdsWithin] with τ hτ
        change τ < 1 / 2 at hτ
        change 0 < 3 * (1 - 2 * τ)
        linarith
    simpa only [Pi.inv_apply, div_eq_mul_inv] using ht.inv_tendsto_nhdsGT_zero.const_mul_atTop hY
  · have ht : Tendsto (fun τ : ℝ => 2 * (1 + τ)) (𝓝[>] (-1)) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.2
      constructor
      · have hid : Tendsto (fun τ : ℝ => τ) (𝓝[>] (-1)) (𝓝 (-1)) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using ((tendsto_const_nhds.add hid).const_mul 2 :
          Tendsto (fun τ : ℝ => 2 * (1 + τ)) (𝓝[>] (-1)) (𝓝 (2 * (1 + (-1)))))
      · filter_upwards [eventually_mem_nhdsWithin] with τ hτ
        change -1 < τ at hτ
        change 0 < 2 * (1 + τ)
        linarith
    simpa only [Pi.inv_apply, div_eq_mul_inv] using ht.inv_tendsto_nhdsGT_zero.const_mul_atTop hY

end MathlibExt.Physics
