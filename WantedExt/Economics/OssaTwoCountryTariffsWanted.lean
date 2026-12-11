/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! # Ossa's two-country model of tariffs with production relocation -/

@[expose] public section

open MeasureTheory
open scoped Interval

namespace WantedExt.Economics.OssaTwoCountryTariffsWanted

private theorem mass_bounds (L M μ k x y : ℝ)
    (hL : 0 < L) (hM : 0 < M) (hμ : 0 < μ) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hx1 : x < 1) (hy1 : y < 1)
    (hshare : x ≤ L / (L + M)) (hμy : μ ≤ 1 - y) :
    0 < μ / k * (L / (1 - y) - x * M / (1 - x)) ∧
      μ / k * (L / (1 - y) - x * M / (1 - x)) * k < L := by
  have hdx : 0 < 1 - x := sub_pos.mpr hx1
  have hdy : 0 < 1 - y := sub_pos.mpr hy1
  have hbound : x * M / (1 - x) ≤ L := by
    rw [div_le_iff₀ hdx]
    have hs := (le_div_iff₀ (show 0 < L + M by positivity)).mp hshare
    nlinarith
  have hstrict : L < L / (1 - y) := by
    rw [lt_div_iff₀ hdy]
    nlinarith
  have hpos : 0 < L / (1 - y) - x * M / (1 - x) := by linarith
  refine ⟨mul_pos (div_pos hμ hk) hpos, ?_⟩
  have hupper : μ * (L / (1 - y)) ≤ L := by
    rw [← mul_div_assoc, div_le_iff₀ hdy]
    nlinarith
  have hsub : 0 < μ * (x * M / (1 - x)) := by positivity
  have heq : μ / k * (L / (1 - y) - x * M / (1 - x)) * k =
      μ * (L / (1 - y) - x * M / (1 - x)) := by
    field_simp
  rw [heq]
  nlinarith

private theorem mass_formula (L M μ k x y A B n₁ n₂ : ℝ)
    (hx : x < 1) (hy : y < 1) (hxy : x * y < 1)
    (hA : A * (n₁ + x * n₂) = 1) (hB : B * (y * n₁ + n₂) = 1)
    (hmc₁ : μ * (L * A + y * M * B) = k)
    (hmc₂ : μ * (x * L * A + M * B) = k) :
    n₁ * k = μ * (L / (1 - y) - x * M / (1 - x)) := by
  have ha : μ * L * A * (1 - x * y) = k * (1 - y) := by
    linear_combination hmc₁ - y * hmc₂
  have hb : μ * M * B * (1 - x * y) = k * (1 - x) := by
    linear_combination hmc₂ - x * hmc₁
  have hs₁ : k * (n₁ + x * n₂) * (1 - y) = μ * L * (1 - x * y) := by
    linear_combination -(n₁ + x * n₂) * ha + μ * L * (1 - x * y) * hA
  have hs₂ : k * (y * n₁ + n₂) * (1 - x) = μ * M * (1 - x * y) := by
    linear_combination -(y * n₁ + n₂) * hb + μ * M * (1 - x * y) * hB
  have heq : (n₁ * k * ((1 - y) * (1 - x)) -
      μ * (L * (1 - x) - x * M * (1 - y))) * (1 - x * y) = 0 := by
    linear_combination (1 - x) * hs₁ - x * (1 - y) * hs₂
  have hzero := (mul_eq_zero.mp heq).resolve_right (ne_of_gt (sub_pos.mpr hxy))
  have hdx := ne_of_gt (sub_pos.mpr hx)
  have hdy := ne_of_gt (sub_pos.mpr hy)
  field_simp
  nlinarith [hzero]

structure EquilibriumData where
  varietyMass₁ : ℝ
  varietyMass₂ : ℝ
  priceIndex₁ : ℝ
  priceIndex₂ : ℝ

def EquilibriumConditions (L₁ L₂ σ μ p q T₂₁ T₁₂ : ℝ) (e : EquilibriumData) : Prop :=
  0 < e.varietyMass₁ ∧ 0 < e.varietyMass₂ ∧
  0 < e.priceIndex₁ ∧ 0 < e.priceIndex₂ ∧
  e.priceIndex₁ = (e.varietyMass₁ * p ^ (1 - σ) +
    e.varietyMass₂ * (p * T₂₁) ^ (1 - σ)) ^ (1 / (1 - σ)) ∧
  e.priceIndex₂ = (e.varietyMass₁ * (p * T₁₂) ^ (1 - σ) +
    e.varietyMass₂ * p ^ (1 - σ)) ^ (1 / (1 - σ)) ∧
  q = p ^ (-σ) * e.priceIndex₁ ^ (σ - 1) * μ * L₁ +
    p ^ (-σ) * T₁₂ ^ (1 - σ) * e.priceIndex₂ ^ (σ - 1) * μ * L₂ ∧
  q = p ^ (-σ) * T₂₁ ^ (1 - σ) * e.priceIndex₁ ^ (σ - 1) * μ * L₁ +
    p ^ (-σ) * e.priceIndex₂ ^ (σ - 1) * μ * L₂

private theorem index_power (z σ : ℝ) (hz : 0 < z) (hσ : 1 < σ) :
    (z ^ (1 / (1 - σ))) ^ (σ - 1) = z⁻¹ := by
  rw [show σ - 1 = -(1 - σ) by ring,
    Real.rpow_neg (le_of_lt (Real.rpow_pos_of_pos hz _)), one_div,
    Real.rpow_inv_rpow hz.le (by linarith)]

private theorem price_power (p σ : ℝ) (hp : 0 < p) :
    p ^ (-σ) = p ^ (1 - σ) / p := by
  rw [show -σ = (1 - σ) - 1 by ring, Real.rpow_sub hp, Real.rpow_one]

private theorem equilibrium_exists (L M σ μ p q T₂₁ T₁₂ : ℝ)
    (hL : 0 < L) (hM : 0 < M) (hσ : 1 < σ) (hμ : 0 < μ)
    (hp : 0 < p) (hq : 0 < q) (hT₂₁ : 0 < T₂₁) (hT₁₂ : 0 < T₁₂)
    (hx1 : T₂₁ ^ (1 - σ) < 1) (hy1 : T₁₂ ^ (1 - σ) < 1)
    (hxL : T₂₁ ^ (1 - σ) ≤ L / (L + M))
    (hyM : T₁₂ ^ (1 - σ) ≤ M / (L + M))
    (hμx : μ ≤ 1 - T₂₁ ^ (1 - σ)) (hμy : μ ≤ 1 - T₁₂ ^ (1 - σ)) :
    ∃ e : EquilibriumData, EquilibriumConditions L M σ μ p q T₂₁ T₁₂ e := by
  let x := T₂₁ ^ (1 - σ)
  let y := T₁₂ ^ (1 - σ)
  let d := μ / (q * p)
  let n₁ := d * (L / (1 - y) - x * M / (1 - x))
  let n₂ := d * (M / (1 - x) - y * L / (1 - y))
  have hx : 0 < x := Real.rpow_pos_of_pos hT₂₁ _
  have hy : 0 < y := Real.rpow_pos_of_pos hT₁₂ _
  have hk : 0 < q * p := mul_pos hq hp
  have hn₁ : 0 < n₁ :=
    (mass_bounds L M μ (q * p) x y hL hM hμ hk hx hy hx1 hy1 hxL hμy).1
  have hn₂ : 0 < n₂ :=
    (mass_bounds M L μ (q * p) y x hM hL hμ hk hy hx hy1 hx1
      (by simpa [add_comm] using hyM) hμx).1
  have hdx : 0 < 1 - x := sub_pos.mpr hx1
  have hdy : 0 < 1 - y := sub_pos.mpr hy1
  have hxy : x * y < 1 :=
    (mul_lt_mul_of_pos_right hx1 hy).trans (by simpa using hy1)
  have hdet : 0 < 1 - x * y := sub_pos.mpr hxy
  have hs₁ : n₁ + x * n₂ = d * L * (1 - x * y) / (1 - y) := by
    dsimp [n₁, n₂]
    field_simp
    ring
  have hs₂ : y * n₁ + n₂ = d * M * (1 - x * y) / (1 - x) := by
    dsimp [n₁, n₂]
    field_simp
    ring
  have hS₁ : 0 < n₁ + x * n₂ := by positivity
  have hS₂ : 0 < y * n₁ + n₂ := by positivity
  have hP : 0 < p ^ (1 - σ) := Real.rpow_pos_of_pos hp _
  let G₁ := (p ^ (1 - σ) * (n₁ + x * n₂)) ^ (1 / (1 - σ))
  let G₂ := (p ^ (1 - σ) * (y * n₁ + n₂)) ^ (1 / (1 - σ))
  have hG₁ : 0 < G₁ := Real.rpow_pos_of_pos (mul_pos hP hS₁) _
  have hG₂ : 0 < G₂ := Real.rpow_pos_of_pos (mul_pos hP hS₂) _
  have hpow₁ : G₁ ^ (σ - 1) = (p ^ (1 - σ) * (n₁ + x * n₂))⁻¹ :=
    index_power _ σ (mul_pos hP hS₁) hσ
  have hpow₂ : G₂ ^ (σ - 1) = (p ^ (1 - σ) * (y * n₁ + n₂))⁻¹ :=
    index_power _ σ (mul_pos hP hS₂) hσ
  have hmc₁ : μ * (L / (n₁ + x * n₂) + y * M / (y * n₁ + n₂)) = q * p := by
    rw [hs₁, hs₂]
    dsimp [d]
    field_simp
    ring
  have hmc₂ : μ * (x * L / (n₁ + x * n₂) + M / (y * n₁ + n₂)) = q * p := by
    rw [hs₁, hs₂]
    dsimp [d]
    field_simp
    ring
  refine ⟨⟨n₁, n₂, G₁, G₂⟩, hn₁, hn₂, hG₁, hG₂, ?_, ?_, ?_, ?_⟩
  · dsimp [G₁]
    rw [Real.mul_rpow hp.le hT₂₁.le]
    congr 1
    dsimp [x]
    ring
  · dsimp [G₂]
    rw [Real.mul_rpow hp.le hT₁₂.le]
    congr 1
    dsimp [y]
    ring
  · change q = p ^ (-σ) * G₁ ^ (σ - 1) * μ * L +
      p ^ (-σ) * y * G₂ ^ (σ - 1) * μ * M
    rw [price_power p σ hp, hpow₁, hpow₂]
    field_simp at hmc₁ ⊢
    linear_combination -hmc₁
  · change q = p ^ (-σ) * x * G₁ ^ (σ - 1) * μ * L +
      p ^ (-σ) * G₂ ^ (σ - 1) * μ * M
    rw [price_power p σ hp, hpow₁, hpow₂]
    field_simp at hmc₂ ⊢
    linear_combination -hmc₂

private theorem equilibrium_mass_formula (L M σ μ p q T₂₁ T₁₂ : ℝ)
    (hσ : 1 < σ) (hp : 0 < p) (hT₂₁ : 0 < T₂₁) (hT₁₂ : 0 < T₁₂)
    (hx1 : T₂₁ ^ (1 - σ) < 1) (hy1 : T₁₂ ^ (1 - σ) < 1)
    (e : EquilibriumData) (he : EquilibriumConditions L M σ μ p q T₂₁ T₁₂ e) :
    e.varietyMass₁ * (q * p) = μ * (L / (1 - T₁₂ ^ (1 - σ)) -
      T₂₁ ^ (1 - σ) * M / (1 - T₂₁ ^ (1 - σ))) ∧
    e.varietyMass₂ * (q * p) = μ * (M / (1 - T₂₁ ^ (1 - σ)) -
      T₁₂ ^ (1 - σ) * L / (1 - T₁₂ ^ (1 - σ))) := by
  obtain ⟨hn₁, hn₂, _, _, hG₁, hG₂, hm₁, hm₂⟩ := he
  let x := T₂₁ ^ (1 - σ)
  let y := T₁₂ ^ (1 - σ)
  let P := p ^ (1 - σ)
  let A := P * e.priceIndex₁ ^ (σ - 1)
  let B := P * e.priceIndex₂ ^ (σ - 1)
  have hx : 0 < x := Real.rpow_pos_of_pos hT₂₁ _
  have hy : 0 < y := Real.rpow_pos_of_pos hT₁₂ _
  have hxy : x * y < 1 :=
    (mul_lt_mul_of_pos_right hx1 hy).trans (by simpa using hy1)
  have hP : 0 < P := Real.rpow_pos_of_pos hp _
  have hS₁ : 0 < e.varietyMass₁ + x * e.varietyMass₂ := by positivity
  have hS₂ : 0 < y * e.varietyMass₁ + e.varietyMass₂ := by positivity
  have hi₁ : e.priceIndex₁ =
      (P * (e.varietyMass₁ + x * e.varietyMass₂)) ^ (1 / (1 - σ)) := by
    rw [hG₁, Real.mul_rpow hp.le hT₂₁.le]
    congr 1
    dsimp [P, x]
    ring
  have hi₂ : e.priceIndex₂ =
      (P * (y * e.varietyMass₁ + e.varietyMass₂)) ^ (1 / (1 - σ)) := by
    rw [hG₂, Real.mul_rpow hp.le hT₁₂.le]
    congr 1
    dsimp [P, y]
    ring
  have hA : A * (e.varietyMass₁ + x * e.varietyMass₂) = 1 := by
    dsimp [A]
    rw [hi₁, index_power _ σ (mul_pos hP hS₁) hσ]
    field_simp
  have hB : B * (y * e.varietyMass₁ + e.varietyMass₂) = 1 := by
    dsimp [B]
    rw [hi₂, index_power _ σ (mul_pos hP hS₂) hσ]
    field_simp
  have hmc₁ : μ * (L * A + y * M * B) = q * p := by
    rw [price_power p σ hp] at hm₁
    field_simp at hm₁
    dsimp [A, B, P, y]
    linear_combination -hm₁
  have hmc₂ : μ * (x * L * A + M * B) = q * p := by
    rw [price_power p σ hp] at hm₂
    field_simp at hm₂
    dsimp [A, B, P, x]
    linear_combination -hm₂
  exact ⟨mass_formula L M μ (q * p) x y A B e.varietyMass₁ e.varietyMass₂
    hx1 hy1 hxy hA hB hmc₁ hmc₂,
    mass_formula M L μ (q * p) y x B A e.varietyMass₂ e.varietyMass₁
      hy1 hx1 (by simpa [mul_comm] using hxy)
      (by simpa [add_comm, mul_comm] using hB)
      (by simpa [add_comm, mul_comm] using hA)
      (by simpa [add_comm, mul_comm, mul_left_comm, mul_assoc] using hmc₂)
      (by simpa [add_comm, mul_comm, mul_left_comm, mul_assoc] using hmc₁)⟩

private theorem equilibrium_nonmanufacturing (L M σ μ p q T₂₁ T₁₂ : ℝ)
    (hL : 0 < L) (hM : 0 < M) (hσ : 1 < σ) (hμ : 0 < μ)
    (hp : 0 < p) (hq : 0 < q) (hT₂₁ : 0 < T₂₁) (hT₁₂ : 0 < T₁₂)
    (hx1 : T₂₁ ^ (1 - σ) < 1) (hy1 : T₁₂ ^ (1 - σ) < 1)
    (hxL : T₂₁ ^ (1 - σ) ≤ L / (L + M))
    (hyM : T₁₂ ^ (1 - σ) ≤ M / (L + M))
    (hμx : μ ≤ 1 - T₂₁ ^ (1 - σ)) (hμy : μ ≤ 1 - T₁₂ ^ (1 - σ))
    (e : EquilibriumData) (he : EquilibriumConditions L M σ μ p q T₂₁ T₁₂ e) :
    0 < L - e.varietyMass₁ * (q * p) ∧ 0 < M - e.varietyMass₂ * (q * p) := by
  have hk : 0 < q * p := mul_pos hq hp
  have hx := Real.rpow_pos_of_pos hT₂₁ (1 - σ)
  have hy := Real.rpow_pos_of_pos hT₁₂ (1 - σ)
  obtain ⟨hn₁, hn₂⟩ := equilibrium_mass_formula L M σ μ p q T₂₁ T₁₂
    hσ hp hT₂₁ hT₁₂ hx1 hy1 e he
  have hb₁ := (mass_bounds L M μ (q * p) _ _ hL hM hμ hk hx hy
    hx1 hy1 hxL hμy).2
  have hb₂ := (mass_bounds M L μ (q * p) _ _ hM hL hμ hk hy hx
    hy1 hx1 (by simpa [add_comm] using hyM) hμx).2
  have hc₁ : μ / (q * p) * (L / (1 - T₁₂ ^ (1 - σ)) -
      T₂₁ ^ (1 - σ) * M / (1 - T₂₁ ^ (1 - σ))) * (q * p) =
      e.varietyMass₁ * (q * p) := by
    rw [hn₁]
    field_simp
  have hc₂ : μ / (q * p) * (M / (1 - T₂₁ ^ (1 - σ)) -
      T₁₂ ^ (1 - σ) * L / (1 - T₁₂ ^ (1 - σ))) * (q * p) =
      e.varietyMass₂ * (q * p) := by
    rw [hn₂]
    field_simp
  rw [hc₁] at hb₁
  rw [hc₂] at hb₂
  exact ⟨sub_pos.mpr hb₁, sub_pos.mpr hb₂⟩

private theorem tariff_bounds (L M σ μ θ t : ℝ) (hL : 0 < L) (hM : 0 < M)
    (hσ : 1 < σ) (hθ : 1 < θ)
    (hman : (L / (L + M)) ^ (1 / (1 - σ)) ≤ θ)
    (hnonman : μ ≤ 1 - θ ^ (1 - σ)) (ht : 0 ≤ t) :
    0 < θ * (1 + t) ∧ (θ * (1 + t)) ^ (1 - σ) < 1 ∧
    (θ * (1 + t)) ^ (1 - σ) ≤ L / (L + M) ∧
    μ ≤ 1 - (θ * (1 + t)) ^ (1 - σ) := by
  have hθpos : 0 < θ := by linarith
  have hcost : θ ≤ θ * (1 + t) := by nlinarith
  have hshare : 0 < L / (L + M) := div_pos hL (by positivity)
  have hr : 1 - σ < 0 := by linarith
  have hbound := Real.rpow_le_rpow_of_nonpos
    (Real.rpow_pos_of_pos hshare (1 / (1 - σ))) hman hr.le
  rw [one_div, Real.rpow_inv_rpow hshare.le (ne_of_lt hr)] at hbound
  have htariff := Real.rpow_le_rpow_of_nonpos hθpos hcost hr.le
  exact ⟨hθpos.trans_le hcost,
    Real.rpow_lt_one_of_one_lt_of_neg (hθ.trans_le hcost) hr,
    htariff.trans hbound, by linarith⟩

structure ModelData where
  utility : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ
  manufacturingLabor : ℝ → ℝ
  nonmanufacturingLabor : ℝ → ℝ
  wage : ℝ × ℝ
  nonmanufacturingPrice : ℝ × ℝ
  nonmanufacturingTradeCost : ℝ
  tradeFactor : ℝ → ℝ
  tariffRevenue : ℝ → ℝ → ℝ
  breakevenOutput : ℝ
  factoryPrice : ℝ
  indirectUtility : ℝ → ℝ → ℝ
  welfare : EquilibriumData → ℝ × ℝ
  IsEquilibrium : ℝ → ℝ → EquilibriumData → Prop
  IsParetoEfficient : ℝ → ℝ → Prop

theorem equilibrium_exists_and_nonmanufacturing_active (L₁ L₂ σ μ f c θ tbar : ℝ)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hσ : 1 < σ) (hμ : μ ∈ Set.Ioo 0 1)
    (hf : 0 < f) (hc : 0 < c) (hθ : 1 < θ)
    (hman₁ : (L₁ / (L₁ + L₂)) ^ (1 / (1 - σ)) ≤ θ)
    (hman₂ : (L₂ / (L₁ + L₂)) ^ (1 / (1 - σ)) ≤ θ)
    (hnonman : μ ≤ 1 - θ ^ (1 - σ)) (data : ModelData)
    (hfirm : data.breakevenOutput = f * (σ - 1) / c ∧
      data.factoryPrice = σ * c / (σ - 1))
    (htrade : ∀ t ∈ Set.Icc 0 tbar, data.tradeFactor t = θ * (1 + t))
    (heq : ∀ (t₂₁ t₁₂ : ℝ) (e : EquilibriumData), data.IsEquilibrium t₂₁ t₁₂ e ↔
      t₂₁ ∈ Set.Icc 0 tbar ∧ t₁₂ ∈ Set.Icc 0 tbar ∧
      EquilibriumConditions L₁ L₂ σ μ data.factoryPrice data.breakevenOutput
        (data.tradeFactor t₂₁) (data.tradeFactor t₁₂) e) :
    (∀ t₂₁ t₁₂ : ℝ, t₂₁ ∈ Set.Icc 0 tbar → t₁₂ ∈ Set.Icc 0 tbar →
      ∃ e : EquilibriumData, data.IsEquilibrium t₂₁ t₁₂ e) ∧
    (∀ (t₂₁ t₁₂ : ℝ) (e : EquilibriumData), data.IsEquilibrium t₂₁ t₁₂ e →
      0 < L₁ - e.varietyMass₁ * (f + c * data.breakevenOutput) ∧
      0 < L₂ - e.varietyMass₂ * (f + c * data.breakevenOutput)) := by
  have hp : 0 < data.factoryPrice := by
    rw [hfirm.2]
    exact div_pos (mul_pos (by linarith) hc) (by linarith)
  have hq : 0 < data.breakevenOutput := by
    rw [hfirm.1]
    exact div_pos (mul_pos hf (by linarith)) hc
  have hqp : data.breakevenOutput * data.factoryPrice =
      f + c * data.breakevenOutput := by
    rw [hfirm.1, hfirm.2]
    field_simp
    ring
  have hs : ∀ t₂₁ t₁₂ : ℝ, t₂₁ ∈ Set.Icc 0 tbar → t₁₂ ∈ Set.Icc 0 tbar →
      (∃ e : EquilibriumData, data.IsEquilibrium t₂₁ t₁₂ e) ∧
      (∀ e : EquilibriumData, data.IsEquilibrium t₂₁ t₁₂ e →
        0 < L₁ - e.varietyMass₁ * (f + c * data.breakevenOutput) ∧
        0 < L₂ - e.varietyMass₂ * (f + c * data.breakevenOutput)) := by
    intro t₂₁ t₁₂ ht₂₁ ht₁₂
    obtain ⟨hT₂₁, hx1, hxL, hμx⟩ :=
      tariff_bounds L₁ L₂ σ μ θ t₂₁ hL₁ hL₂ hσ hθ hman₁ hnonman ht₂₁.1
    obtain ⟨hT₁₂, hy1, hyM, hμy⟩ :=
      tariff_bounds L₂ L₁ σ μ θ t₁₂ hL₂ hL₁ hσ hθ
        (by simpa [add_comm] using hman₂) hnonman ht₁₂.1
    rw [add_comm L₂ L₁] at hyM
    have hcond : ∀ e : EquilibriumData, data.IsEquilibrium t₂₁ t₁₂ e ↔
        EquilibriumConditions L₁ L₂ σ μ data.factoryPrice data.breakevenOutput
          (θ * (1 + t₂₁)) (θ * (1 + t₁₂)) e := by
      intro e
      rw [heq, htrade _ ht₂₁, htrade _ ht₁₂]
      simp only [ht₂₁, ht₁₂, true_and]
    refine ⟨?_, ?_⟩
    · obtain ⟨e, he⟩ := equilibrium_exists L₁ L₂ σ μ data.factoryPrice
        data.breakevenOutput _ _ hL₁ hL₂ hσ hμ.1 hp hq hT₂₁ hT₁₂
        hx1 hy1 hxL hyM hμx hμy
      exact ⟨e, (hcond e).mpr he⟩
    · intro e he
      have h := equilibrium_nonmanufacturing L₁ L₂ σ μ data.factoryPrice
        data.breakevenOutput _ _ hL₁ hL₂ hσ hμ.1 hp hq hT₂₁ hT₁₂
        hx1 hy1 hxL hyM hμx hμy e ((hcond e).mp he)
      rwa [hqp] at h
  refine ⟨fun t₂₁ t₁₂ ht₂₁ ht₁₂ => (hs t₂₁ t₁₂ ht₂₁ ht₁₂).1, ?_⟩
  intro t₂₁ t₁₂ e he
  have h := (heq t₂₁ t₁₂ e).mp he
  exact (hs t₂₁ t₁₂ h.1 h.2.1).2 e he

/-- **Ossa's two-country model of tariffs with production relocation.** For labor
endowments `0 < L₁, L₂`, elasticity `1 < σ`, manufacturing expenditure share
`μ ∈ (0, 1)`, technology `0 < f, c`, transport cost `1 < θ` and a finite real
tariff cap `0 < tbar`, assume
`(L_j / (L₁ + L₂)) ^ (1 / (1 - σ)) ≤ θ` for `j = 1, 2` and
`μ ≤ 1 - θ ^ (1 - σ)`. Each country has `L_j` workers supplying unit labor.

Preferences are
`((∫ v in 0..n₁, m₁ v ^ ((σ - 1) / σ)) +
(∫ v in 0..n₂, m₂ v ^ ((σ - 1) / σ))) ^
(μ * σ / (σ - 1)) * Y ^ (1 - μ)` for `n₁, n₂, Y ≥ 0`, profiles nonnegative
on `[0, n_i]`, and powered profiles interval-integrable for Lebesgue measure.
Powered-profile integrability is a formal domain convention. For `n ≥ 0`,
Mathlib's interval integral uses `(0, n]`; Lebesgue-null endpoints do not change
integrability or the integral. All powers are real powers, and the functions
are specified only on the stated domains.

Manufacturing labor is `f + c * q` for output `q ≥ 0`; nonmanufacturing labor
is output for output `l ≥ 0`. Nonmanufacturing trade factor is `1`, its price
is `(1, 1)`, and wages are `(1, 1)`. A manufacturing shipment requires
`θ * (1 + t)` units per unit arriving, with `t ∈ [0, tbar]`; tariffs raise no
revenue. Monopolistic competition, free entry and competitive nonmanufacturing
production motivate these equations; optimization behavior is not formalized.

Break-even output is `q = f * (σ - 1) / c` and factory price is
`p = σ * c / (σ - 1)`. Equilibrium means admissible tariffs `t₂₁, t₁₂`, positive
variety masses `n₁, n₂` and price indices `G₁, G₂`, and the equations
`G₁ = (n₁ * p ^ (1 - σ) + n₂ * (p * θ * (1 + t₂₁)) ^ (1 - σ)) ^ (1 / (1 - σ))`,
`G₂ = (n₁ * (p * θ * (1 + t₁₂)) ^ (1 - σ) + n₂ * p ^ (1 - σ)) ^ (1 / (1 - σ))`,
`q = p ^ (-σ) * G₁ ^ (σ - 1) * μ * L₁ +
p ^ (-σ) * (θ * (1 + t₁₂)) ^ (1 - σ) * G₂ ^ (σ - 1) * μ * L₂`, and
`q = p ^ (-σ) * (θ * (1 + t₂₁)) ^ (1 - σ) * G₁ ^ (σ - 1) * μ * L₁ +
p ^ (-σ) * G₂ ^ (σ - 1) * μ * L₂`.
The predicate neither selects a solution nor derives firms' decisions.

Indirect utility is `μ ^ μ * (1 - μ) ^ (1 - μ) * I * G ^ (-μ)` for income
`I ≥ 0` and price index `G > 0`; welfare evaluates it at `I = L_j`.
A tariff pair is Pareto efficient if it is admissible and every equilibrium
at it is undominated by any equilibrium at an admissible pair giving both
countries weakly greater welfare and one strictly greater welfare. Quantifying
over equilibria is a formal convention and does not assume uniqueness.

Equilibrium existence and strict positivity of residual nonmanufacturing labor
are results about these defining equations, proved separately in
`equilibrium_exists_and_nonmanufacturing_active`; they are not defining conditions.

Source: R. Ossa, "A “new trade” theory of GATT/WTO negotiations",
Journal of Political Economy 119(1):122–152 (2011),
https://doi.org/10.1086/659371, published version, Section II.A.1 (preferences
(1), technologies (2)–(3), trade costs and tariffs), Section II.A.2 (numeraire,
market clearing (4)–(5), break-even output, prices and price indices), the
welfare expression after (8)–(9), and Appendix A.1 (parameter restrictions). -/
def_wanted ossaTwoCountryTariffsModel (L₁ L₂ σ μ f c θ tbar : ℝ)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hσ : 1 < σ) (hμ : μ ∈ Set.Ioo 0 1)
    (hf : 0 < f) (hc : 0 < c)
    (hθ : 1 < θ) (htbar : 0 < tbar)
    (hman₁ : (L₁ / (L₁ + L₂)) ^ (1 / (1 - σ)) ≤ θ)
    (hman₂ : (L₂ / (L₁ + L₂)) ^ (1 / (1 - σ)) ≤ θ)
    (hnonman : μ ≤ 1 - θ ^ (1 - σ)) :
    { data : ModelData //
      (∀ (m₁ m₂ : ℝ → ℝ) (n₁ n₂ Y : ℝ), 0 ≤ n₁ → 0 ≤ n₂ →
        (∀ v ∈ Set.Icc 0 n₁, 0 ≤ m₁ v) →
        (∀ v ∈ Set.Icc 0 n₂, 0 ≤ m₂ v) →
        IntervalIntegrable (fun v => m₁ v ^ ((σ - 1) / σ)) volume 0 n₁ →
        IntervalIntegrable (fun v => m₂ v ^ ((σ - 1) / σ)) volume 0 n₂ →
        0 ≤ Y →
        data.utility m₁ m₂ n₁ n₂ Y =
          ((∫ v in (0 : ℝ)..n₁, m₁ v ^ ((σ - 1) / σ)) +
            (∫ v in (0 : ℝ)..n₂, m₂ v ^ ((σ - 1) / σ))) ^ (μ * σ / (σ - 1)) *
          Y ^ (1 - μ)) ∧
      ((∀ q : ℝ, 0 ≤ q → data.manufacturingLabor q = f + c * q) ∧
        (∀ l : ℝ, 0 ≤ l → data.nonmanufacturingLabor l = l) ∧
        data.wage = (1, 1) ∧
        data.nonmanufacturingPrice = (1, 1) ∧
        data.nonmanufacturingTradeCost = 1) ∧
      ((∀ t ∈ Set.Icc 0 tbar, data.tradeFactor t = θ * (1 + t)) ∧
        (∀ t₂₁ t₁₂ : ℝ, t₂₁ ∈ Set.Icc 0 tbar → t₁₂ ∈ Set.Icc 0 tbar →
          data.tariffRevenue t₂₁ t₁₂ = 0)) ∧
      (data.breakevenOutput = f * (σ - 1) / c ∧
        data.factoryPrice = σ * c / (σ - 1)) ∧
      (∀ (t₂₁ t₁₂ : ℝ) (e : EquilibriumData), data.IsEquilibrium t₂₁ t₁₂ e ↔
        t₂₁ ∈ Set.Icc 0 tbar ∧ t₁₂ ∈ Set.Icc 0 tbar ∧
        EquilibriumConditions L₁ L₂ σ μ data.factoryPrice data.breakevenOutput
          (data.tradeFactor t₂₁) (data.tradeFactor t₁₂) e) ∧
      ((∀ I G : ℝ, 0 ≤ I → 0 < G →
        data.indirectUtility I G = μ ^ μ * (1 - μ) ^ (1 - μ) * I * G ^ (-μ)) ∧
        (∀ e : EquilibriumData, data.welfare e =
          (data.indirectUtility L₁ e.priceIndex₁,
            data.indirectUtility L₂ e.priceIndex₂))) ∧
      (∀ t₂₁ t₁₂ : ℝ, data.IsParetoEfficient t₂₁ t₁₂ ↔
        t₂₁ ∈ Set.Icc 0 tbar ∧ t₁₂ ∈ Set.Icc 0 tbar ∧
        ∀ e : EquilibriumData, data.IsEquilibrium t₂₁ t₁₂ e →
          ∀ t₂₁' t₁₂' : ℝ, t₂₁' ∈ Set.Icc 0 tbar → t₁₂' ∈ Set.Icc 0 tbar →
            ∀ e' : EquilibriumData, data.IsEquilibrium t₂₁' t₁₂' e' →
              ¬ ((data.welfare e').1 ≥ (data.welfare e).1 ∧
                (data.welfare e').2 ≥ (data.welfare e).2 ∧
                ((data.welfare e').1 > (data.welfare e).1 ∨
                  (data.welfare e').2 > (data.welfare e).2))) }

end WantedExt.Economics.OssaTwoCountryTariffsWanted
