/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorField
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak-selection spatial games with two strategies

The two endpoint payoff differences `a = β + θ - δ` and `b = α - (γ - θ)` determine the
normalized cubic. Its endpoint derivatives are `a` and `-b`, not `a` and `b`. The positive
factor in the unnormalized reaction in Durrett's (5.2)–(5.3) matters for speeds and times,
even though it does not change the signs or the roots. The front below is oriented from
frequency one on the left to zero on the right; a positive speed is advance of strategy one.

## References

* R. Durrett, *Spatial evolutionary games with small selection coefficients*, Electron. J.
  Probab. 19 (2014), doi:10.1214/EJP.v19-3621; numbering from arXiv:1406.5876, §§5–6.
-/

@[expose] public section

namespace SpatialEvolutionaryGame

open Set Filter Topology
open Domains.Biology.Dynamics.ReplicatorField (field)
open MathlibExt.Biology.Dynamics.Replicator (meanFitness)

/-- **Two-strategy reaction.** For real endpoint fitness advantages `a, b` and frequency `u`,
`reaction a b u = u(1-u)[a+(b-a)u]`. The polynomial is defined on all reals; frequencies
lie in `[0,1]`.

Sources: R. Durrett, arXiv:1406.5876, (6.2), with the payoff differences in (6.4). -/
noncomputable def reaction (a b u : ℝ) : ℝ := u * (1 - u) * (a + (b - a) * u)

/-- **Modified game gives the cubic.** For real payoffs `α, β, γ, δ`, shift `θ` and real `u`,
the first replicator coordinate for rows `(α, β+θ)` and `(γ-θ, δ)` at `(u,1-u)` is the
reaction with endpoint differences `β+θ-δ` and `α-(γ-θ)`. Index zero denotes strategy one.

Sources: R. Durrett, arXiv:1406.5876, (5.1), (6.2)–(6.4). -/
theorem modifiedGame_field (α β γ δ θ u : ℝ) :
    field (!![α, β + θ; γ - θ, δ] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![u, 1 - u] 0 =
      reaction (β + θ - δ) (α - (γ - θ)) u := by
  simp [field, meanFitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two, reaction]
  ring

/-- **Birth–Death payoff shift.** For real payoffs, real coefficients `p₁ ≠ 0, p₂` and real
`u`, adding the pair correction `p₂ u(1-u)(α+β-γ-δ)` to `p₁` times the original replicator
field gives `p₁` times the shifted cubic with `θ=(p₂/p₁)(α+β-γ-δ)`. In Durrett's model the
coefficients are the probabilities `p(0|v₁|v₁+v₂)` and `p(0|v₁,v₁+v₂)` respectively.

Sources: R. Durrett, arXiv:1406.5876, (5.2), (6.4). -/
theorem birthDeath_reaction (α β γ δ p₁ p₂ u : ℝ) (h : p₁ ≠ 0) :
    let θ := p₂ / p₁ * (α + β - γ - δ)
    p₁ * reaction (β - δ) (α - γ) u + p₂ * u * (1 - u) * (α + β - γ - δ) =
      p₁ * reaction (β + θ - δ) (α - (γ - θ)) u := by
  dsimp [reaction]
  field_simp
  ring

/-- **Death–Birth payoff shift.** For real payoffs, coefficients `p₁ ≠ 0, p₂, q`, effective
neighbor number `κ ≠ 0` and real `u`, subtracting `(q/κ)u(1-u)(β-γ)` from the Birth–Death
form gives `p₁` times the shifted cubic with `θ=(p₂/p₁)(α+β-γ-δ)-q/(κp₁)(β-γ)`.
Here the source uses the barred probabilities `p(v₁|v₂|v₂+v₃)`, `p(v₁|v₂,v₂+v₃)` and
`q=p(v₁|v₂)`, with independent steps of the dispersal walk.

Sources: R. Durrett, arXiv:1406.5876, (5.3), (6.4) and the paragraph following it. -/
theorem deathBirth_reaction (α β γ δ p₁ p₂ q κ u : ℝ) (hp : p₁ ≠ 0) (hκ : κ ≠ 0) :
    let θ := p₂ / p₁ * (α + β - γ - δ) - q / (κ * p₁) * (β - γ)
    p₁ * reaction (β - δ) (α - γ) u + p₂ * u * (1 - u) * (α + β - γ - δ) -
        q / κ * u * (1 - u) * (β - γ) = p₁ * reaction (β + θ - δ) (α - (γ - θ)) u := by
  dsimp [reaction]
  field_simp
  ring

/-- **All zeros, including neutral games.** For real advantages `a, b` and real `u`, the cubic
vanishes exactly at `0`, at `1`, or when its affine factor vanishes. In particular all `u` are
zeros if `a=b=0`.

Sources: R. Durrett, arXiv:1406.5876, (6.2)–(6.3); degenerate cases derived here. -/
theorem reaction_eq_zero_iff (a b u : ℝ) : reaction a b u = 0 ↔
    u = 0 ∨ u = 1 ∨ a + (b - a) * u = 0 := by
  simp only [reaction, mul_eq_zero, sub_eq_zero, or_assoc]
  rw [eq_comm (a := (1 : ℝ)) (b := u)]

/-- **Endpoint slopes.** For any real `a,b`, the derivatives of the reaction at zero and one
are `a` and `-b`, respectively.

Sources: R. Durrett, arXiv:1406.5876, §6.1, from (6.2). -/
theorem reaction_endpoint_derivatives (a b : ℝ) :
    deriv (reaction a b) 0 = a ∧ deriv (reaction a b) 1 = -b := by
  have hd (u : ℝ) : HasDerivAt (reaction a b)
      ((1 * (1 - u) + u * (-1)) * (a + (b - a) * u) + u * (1 - u) * ((b - a) * 1)) u :=
    ((hasDerivAt_id' u).fun_mul ((hasDerivAt_id' u).const_sub 1)).fun_mul
      (((hasDerivAt_id' u).const_mul (b - a)).const_add a)
  exact ⟨by simpa using (hd 0).deriv, by simpa using (hd 1).deriv⟩

/-- **Third root.** For real `a ≠ b` and `0 < u < 1`, the cubic vanishes if and only if
`u=a/(a-b)`. This does not assert that the quotient is interior.

Sources: R. Durrett, arXiv:1406.5876, (6.3). -/
theorem interior_root_iff {a b u : ℝ} (hab : a ≠ b) (hu : u ∈ Ioo 0 1) :
    reaction a b u = 0 ↔ u = a / (a - b) := by
  rw [reaction_eq_zero_iff, or_iff_right hu.1.ne', or_iff_right hu.2.ne,
    eq_div_iff (sub_ne_zero.mpr hab)]
  constructor <;> intro h <;> linarith only [h]

private theorem factor {a b : ℝ} (hab : a ≠ b) (u : ℝ) :
    reaction a b u = u * (1 - u) * ((b - a) * (u - a / (a - b))) := by
  unfold reaction
  field_simp [sub_ne_zero.mpr hab]
  ring

/-- **Attracting interior root (S₁).** If `0 < a` and `b < 0`, `r=a/(a-b)` lies in `(0,1)`.
At every interior `u` the reaction is positive exactly below `r` and negative exactly above it.

Sources: R. Durrett, arXiv:1406.5876, §6.1, (6.3), (6.5). -/
theorem attracting_regime {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    let r := a / (a - b)
    r ∈ Ioo 0 1 ∧ ∀ u ∈ Ioo (0 : ℝ) 1,
      (0 < reaction a b u ↔ u < r) ∧ (reaction a b u < 0 ↔ r < u) := by
  dsimp only
  have h := sub_pos.mpr (hb.trans ha)
  refine ⟨⟨div_pos ha h, (div_lt_one h).2 (by linarith)⟩, ?_⟩
  intro u hu
  rw [factor (hb.trans ha).ne' u]
  have hpos := mul_pos hu.1 (sub_pos.mpr hu.2)
  simp [hpos, hpos.not_gt, sub_neg.mpr (hb.trans ha),
    (sub_neg.mpr (hb.trans ha)).not_gt, mul_pos_iff, mul_neg_iff, sub_neg, sub_pos]

/-- **Repelling interior root (S₂).** If `a < 0` and `0 < b`, `r=a/(a-b)` lies in `(0,1)`.
At every interior `u` the reaction is positive exactly above `r` and negative exactly below it.

Sources: R. Durrett, arXiv:1406.5876, §6.1, (6.3), (6.5). -/
theorem bistable_regime {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    let r := a / (a - b)
    r ∈ Ioo 0 1 ∧ ∀ u ∈ Ioo (0 : ℝ) 1,
      (0 < reaction a b u ↔ r < u) ∧ (reaction a b u < 0 ↔ u < r) := by
  dsimp only
  have h := sub_neg.mpr (ha.trans hb)
  refine ⟨⟨div_pos_of_neg_of_neg ha h, (div_lt_one_of_neg h).2 (by linarith)⟩, ?_⟩
  intro u hu
  rw [factor (ha.trans hb).ne u]
  have hpos := mul_pos hu.1 (sub_pos.mpr hu.2)
  simp [hpos, hpos.not_gt, sub_pos.mpr (ha.trans hb),
    (sub_pos.mpr (ha.trans hb)).not_gt, mul_neg_iff, sub_neg, sub_pos]

/-- **Strict dominance (S₃ and S₄).** For `0<u<1`, two negative endpoint advantages give a
negative reaction; two positive endpoint advantages give a positive reaction.

Sources: R. Durrett, arXiv:1406.5876, §6.1, (6.5). -/
theorem dominance_regimes {a b u : ℝ} (hu : u ∈ Ioo 0 1) :
    (a < 0 → b < 0 → reaction a b u < 0) ∧ (0 < a → 0 < b → 0 < reaction a b u) := by
  have h : a + (b - a) * u = (1 - u) * a + u * b := by ring
  rw [reaction, h]
  have hv := sub_pos.mpr hu.2
  exact ⟨fun ha hb => mul_neg_of_pos_of_neg (mul_pos hu.1 hv)
    (add_neg (mul_neg_of_pos_of_neg hv ha) (mul_neg_of_pos_of_neg hu.1 hb)),
    fun ha hb => mul_pos (mul_pos hu.1 hv) (add_pos (mul_pos hv ha) (mul_pos hu.1 hb))⟩

/-- **Signed area of the reaction.** For arbitrary real endpoint advantages `a,b`, integrating
from zero to one gives `(a+b)/12`.

Sources: derived here by integrating R. Durrett, arXiv:1406.5876, (6.2). -/
theorem integral_reaction (a b : ℝ) : (∫ u in (0 : ℝ)..1, reaction a b u) = (a + b) / 12 := by
  let F := fun x : ℝ => a / 2 * x ^ 2 + (b - 2 * a) / 3 * x ^ 3 - (b - a) / 4 * x ^ 4
  have hF (x : ℝ) : HasDerivAt F (reaction a b x) x := by
    convert! ((((hasDerivAt_id' x).pow 2).const_mul (a / 2)).add
      (((hasDerivAt_id' x).pow 3).const_mul ((b - 2 * a) / 3))).sub
      (((hasDerivAt_id' x).pow 4).const_mul ((b - a) / 4)) using 1
    simp [reaction]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    ((show Continuous (reaction a b) by unfold reaction; fun_prop).intervalIntegrable ..)]
  dsimp [F]
  ring

/-- **Bistable front and speed sign.** For diffusivity `D>0` and endpoint advantages `a<0<b`,
there is a strictly decreasing front `U` for the ansatz `U(x-ct)`, with limits one on the left
and zero on the right. It solves `D U''+c U'+reaction a b U=0`. Its speed has the sign of the
signed area: positive, zero or negative according as the root is below, at or above `1/2`.

Sources: R. Durrett, arXiv:1406.5876, §§6.1, 13.2 (threshold); the explicit sigmoid front,
profile equation and balanced case are derived here. -/
theorem bistable_front {a b D : ℝ} (ha : a < 0) (hb : 0 < b) (hD : 0 < D) :
    ∃ (c : ℝ) (U : ℝ → ℝ), StrictAnti U ∧ Tendsto U atBot (𝓝 1) ∧ Tendsto U atTop (𝓝 0) ∧
      (∀ z, 0 < U z ∧ U z < 1 ∧ DifferentiableAt ℝ U z ∧ DifferentiableAt ℝ (deriv U) z ∧
        D * deriv (deriv U) z + c * deriv U z + reaction a b (U z) = 0) ∧
      Real.sign c = Real.sign (∫ u in (0 : ℝ)..1, reaction a b u) ∧
      Real.sign c = Real.sign (1 / 2 - a / (a - b)) := by
  let k := Real.sqrt ((b - a) / (2 * D))
  have hk : 0 < k := Real.sqrt_pos.2 (div_pos (sub_pos.mpr (ha.trans hb)) (by positivity))
  have hk₂ : 2 * D * k ^ 2 = b - a := by
    have h := Real.sq_sqrt (le_of_lt (div_pos (sub_pos.mpr (ha.trans hb))
      (show 0 < 2 * D by positivity)))
    have ht := (eq_div_iff (by positivity : (2 * D : ℝ) ≠ 0)).mp h
    simpa only [k, mul_comm (2 * D)] using ht
  let U := fun z : ℝ => Real.sigmoid (-k * z)
  let V := fun z : ℝ => -k * (U z * (1 - U z))
  have hU (z : ℝ) : HasDerivAt U (V z) z := by
    convert! (Real.hasDerivAt_sigmoid _).comp z ((hasDerivAt_id' z).const_mul (-k)) using 1
    simp [U, V, mul_comm]
  have hV (z : ℝ) : HasDerivAt V (-k * (V z * (1 - U z) + U z * -V z)) z :=
    ((hU z).fun_mul ((hU z).const_sub 1)).const_mul (-k)
  have hd : deriv U = V := funext fun z => (hU z).deriv
  let c := (a + b) / (2 * k)
  have hc : c * (2 * k) = a + b := (div_mul_cancel₀ _ (by positivity))
  refine ⟨c, U, fun _ _ h => Real.sigmoid_lt (mul_lt_mul_of_neg_left h (neg_neg_of_pos hk)),
    Real.tendsto_sigmoid_atTop.comp (tendsto_id.const_mul_atBot_of_neg (neg_neg_of_pos hk)),
    Real.tendsto_sigmoid_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hk)),
    ?_, ?_, ?_⟩
  · intro z
    refine ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _, (hU z).differentiableAt, ?_⟩
    rw [hd]
    refine ⟨(hV z).differentiableAt, ?_⟩
    rw [(hV z).deriv]
    dsimp only [V, reaction]
    linear_combination (U z * (1 - U z) * (1 - 2 * U z) / 2) * hk₂ -
      (U z * (1 - U z) / 2) * hc
  · rw [integral_reaction]
    have hpos : 0 < 2 * k := by positivity
    norm_num [c, Real.sign, div_lt_iff₀ hpos, lt_div_iff₀ hpos,
      div_lt_iff₀ (by norm_num : (0 : ℝ) < 12), lt_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
  · have hr : 1 / 2 - a / (a - b) = (a + b) / (2 * (b - a)) := by
      field_simp [sub_ne_zero.mpr (ha.trans hb).ne, sub_ne_zero.mpr (ha.trans hb).ne']
      ring
    rw [hr]
    have hpos : 0 < 2 * k := by positivity
    have hg : 0 < 2 * (b - a) := mul_pos (by norm_num) (sub_pos.mpr (ha.trans hb))
    simp [c, Real.sign, div_lt_iff₀ hpos, lt_div_iff₀ hpos, div_lt_iff₀ hg, lt_div_iff₀ hg]

end SpatialEvolutionaryGame
