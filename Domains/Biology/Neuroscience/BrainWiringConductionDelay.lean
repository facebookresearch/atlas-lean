/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conduction delay in local and global brain wiring

Wen and Chklovskii minimize delay at fixed potential connectivity. In their branching model,
write `p` for the fraction of local volume occupied by nonwire, treated as synaptic volume.
Take the nonwire volume to be `n² vₛ`, as in the main text (the synapse occupancy factor is
absorbed into `vₛ`). Equation (31) then gives `d³ = vₛ (1-p)² / p`, while the cube of the
path length is `n² vₛ / p`. These are representatives of proportionalities, not equalities
between measured quantities. The global result keeps both geometric proportionality constants.
-/

@[expose] public section

namespace BrainWiring

open Filter Set Topology
open scoped NNReal

/-- Mean path length in an all-to-all potentially connected local network: the linear size
`n^(2/3) (vₛ/p)^(1/3)` for `n` neurons, synapse volume `vₛ` and nonwire fraction `p`.
The formula is defined on all real inputs using real powers and total division; its geometric
interpretation is for positive sizes and `0 < p < 1`.

Sources: Q. Wen and D. B. Chklovskii, “Segregation of the Brain into Gray and White Matter:
A Design Minimizing Conduction Delays”, PLoS Comput. Biol. 1 (2005), e78, Eqs. (4), (28), (35),
https://doi.org/10.1371/journal.pcbi.0010078. -/
noncomputable def localPathLength (n : ℕ) (vₛ p : ℝ) : ℝ :=
  (n : ℝ) ^ (2 / 3 : ℝ) * (vₛ / p) ^ (1 / 3 : ℝ)

/-- Local wire diameter `(vₛ/p)^(1/3) (1-p)^(2/3)` in the branching model, with `vₛ` the
synapse volume and `p` the nonwire fraction. Real powers and division give a total formula;
only `vₛ > 0` and `0 < p < 1` represent physical designs. Geometric factors are normalized.

Sources: Q. Wen and D. B. Chklovskii, “Segregation of the Brain into Gray and White Matter:
A Design Minimizing Conduction Delays”, PLoS Comput. Biol. 1 (2005), e78, Eqs. (31), (35),
https://doi.org/10.1371/journal.pcbi.0010078. -/
noncomputable def localDiameter (vₛ p : ℝ) : ℝ :=
  (vₛ / p) ^ (1 / 3 : ℝ) * (1 - p) ^ (2 / 3 : ℝ)

/-- Local delay is mean path length divided by nonmyelinated conduction speed `β d^θ`, with
`n` neurons, synapse volume `vₛ`, diameter `d = localDiameter vₛ p`, and nonwire fraction `p`.
This is a total quotient (zero at zero denominator); the model uses positive `n, vₛ, β`,
`0 < p < 1`, and sublinear exponent `0 < θ < 1`.

Sources: Q. Wen and D. B. Chklovskii, “Segregation of the Brain into Gray and White Matter:
A Design Minimizing Conduction Delays”, PLoS Comput. Biol. 1 (2005), e78, Eqs. (1)–(3), (28),
https://doi.org/10.1371/journal.pcbi.0010078. -/
noncomputable def localDelay (n : ℕ) (vₛ β θ p : ℝ) : ℝ :=
  localPathLength n vₛ p / (β * localDiameter vₛ p ^ θ)

private theorem diameter_balance {vₛ p : ℝ} (hv : 0 < vₛ) (hp : p ∈ Ioo 0 1) :
    localDiameter vₛ p ^ 3 * p = vₛ * (1 - p) ^ 2 := by
  rw [localDiameter, mul_pow, ← Real.rpow_mul_natCast (div_nonneg hv.le hp.1.le),
    ← Real.rpow_mul_natCast (sub_nonneg.mpr hp.2.le)]
  norm_num
  field_simp [hp.1.ne']

/-- For positive synapse volume `vₛ` and every positive local wire diameter `d`, there is
exactly one nonwire fraction `p ∈ (0,1)` with `localDiameter vₛ p = d`. Thus optimizing over
fractions misses no positive diameter. Derived here from the normalized branching geometry
`p d³ = vₛ (1-p)²`, not a further assumption on the optimizer.

Sources: Q. Wen and D. B. Chklovskii, “Segregation of the Brain into Gray and White Matter:
A Design Minimizing Conduction Delays”, PLoS Comput. Biol. 1 (2005), e78, Eqs. (31), (35),
https://doi.org/10.1371/journal.pcbi.0010078. -/
theorem existsUnique_fraction {vₛ d : ℝ} (hv : 0 < vₛ) (hd : 0 < d) :
    ∃! p, p ∈ Ioo (0 : ℝ) 1 ∧ localDiameter vₛ p = d := by
  let F (p : ℝ) := vₛ * (1 - p) ^ 2 - d ^ 3 * p
  have hd₃ := pow_pos hd 3
  have hanti : StrictAntiOn F (Icc 0 1) := by
    intro p hp q hq hpq
    have h := pow_le_pow_left₀ (sub_nonneg.mpr hq.2) (sub_le_sub_left hpq.le 1) 2
    dsimp [F]
    linarith only [mul_le_mul_of_nonneg_left h hv.le, mul_lt_mul_of_pos_left hpq hd₃]
  have hcont : Continuous F := by dsimp [F]; fun_prop
  obtain ⟨p, hp, hz⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn
    (show 0 ∈ Icc (F 1) (F 0) by simpa [F] using And.intro hd₃.le hv.le)
  have hi : p ∈ Ioo 0 1 := by
    refine ⟨lt_of_le_of_ne hp.1 ?_, lt_of_le_of_ne hp.2 ?_⟩ <;>
      rintro rfl <;> simp [F, hv.ne', hd.ne'] at hz
  have hbal := diameter_balance hv hi
  have hcube : localDiameter vₛ p ^ 3 = d ^ 3 := by
    apply mul_right_cancel₀ hi.1.ne'
    exact hbal.trans (sub_eq_zero.mp hz)
  have hpos : 0 ≤ localDiameter vₛ p := by
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg hv.le hi.1.le) _)
      (Real.rpow_nonneg (sub_nonneg.mpr hi.2.le) _)
  refine ⟨p, ⟨hi, (pow_left_inj₀ hpos hd.le (by decide : 3 ≠ 0)).mp hcube⟩, ?_⟩
  intro q ⟨hq, hqd⟩
  apply hanti.injOn ⟨hq.1.le, hq.2.le⟩ hp
  rw [hz]
  exact sub_eq_zero.mpr (by rw [← hqd]; exact (diameter_balance hv hq).symm)

private theorem localDelay_factor (n : ℕ) {vₛ p : ℝ} (β θ : ℝ)
    (hv : 0 < vₛ) (hp : p ∈ Ioo 0 1) :
    localDelay n vₛ β θ p = ((n : ℝ) ^ (2 / 3 : ℝ) * vₛ ^ ((1 - θ) / 3) / β) /
      (p ^ ((1 - θ) / 3) * (1 - p) ^ (2 * θ / 3)) := by
  have hq := div_pos hv hp.1
  have hr := sub_pos.mpr hp.2
  unfold localDelay localPathLength localDiameter
  rw [Real.mul_rpow (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg hr.le _),
    ← Real.rpow_mul hq.le, ← Real.rpow_mul hr.le,
    show 2 / 3 * θ = 2 * θ / 3 by ring]
  calc
    _ = (n : ℝ) ^ (2 / 3 : ℝ) * (vₛ / p) ^ ((1 - θ) / 3) / β / (1 - p) ^ (2 * θ / 3) := by
      rw [show (1 - θ) / 3 = 1 / 3 - 1 / 3 * θ by ring, Real.rpow_sub hq]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [Real.div_rpow hv.le hp.1.le]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

private theorem fraction_bound {p w k : ℝ} (hp : p ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1)
    (hk : 0 ≤ k) :
    p ^ (w * k) * (1 - p) ^ ((1 - w) * k) ≤ w ^ (w * k) * (1 - w) ^ ((1 - w) * k) := by
  have hx := sub_pos.mpr hp.2
  have hy := sub_pos.mpr hw.2
  have h := Real.geom_mean_le_arith_mean2_weighted hw.1.le hy.le
    (div_nonneg hp.1.le hw.1.le) (div_nonneg hx.le hy.le) (by ring)
  rw [show w * (p / w) + (1 - w) * ((1 - p) / (1 - w)) = 1 by
    field_simp [hw.1.ne', hy.ne']; ring] at h
  have hh := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (div_nonneg hp.1.le hw.1.le) _)
    (Real.rpow_nonneg (div_nonneg hx.le hy.le) _)) h hk
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg (div_nonneg hp.1.le hw.1.le) _)
    (Real.rpow_nonneg (div_nonneg hx.le hy.le) _), ← Real.rpow_mul (div_nonneg hp.1.le hw.1.le),
    ← Real.rpow_mul (div_nonneg hx.le hy.le), Real.div_rpow hp.1.le hw.1.le,
    Real.div_rpow hx.le hy.le, div_mul_div_comm] at hh
  simpa only [one_mul] using (div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hw.1 _)
    (Real.rpow_pos_of_pos hy _))).mp hh

/-- **Minimum local conduction delay.** For natural neuron count `n`, positive synapse volume
`vₛ` and speed coefficient `β`, and `0 < θ < 1`, the nonwire fraction `(1-θ)/(1+θ)` is
admissible and minimizes the branching-model delay over all fractions in `(0,1)`. Thus the
optimal total volume is a fixed multiple of the nonwire volume. The normalized formula also
allows the degenerate count `n = 0`, when all delays vanish.

Sources: Q. Wen and D. B. Chklovskii, “Segregation of the Brain into Gray and White Matter:
A Design Minimizing Conduction Delays”, PLoS Comput. Biol. 1 (2005), e78, Eqs. (28)–(35),
https://doi.org/10.1371/journal.pcbi.0010078. -/
theorem localDelay_minimum (n : ℕ) {vₛ β θ : ℝ} (hv : 0 < vₛ) (hβ : 0 < β)
    (hθ : θ ∈ Ioo 0 1) :
    (1 - θ) / (1 + θ) ∈ Ioo (0 : ℝ) 1 ∧
      IsMinOn (localDelay n vₛ β θ) (Ioo 0 1) ((1 - θ) / (1 + θ)) := by
  have hsum : 0 < 1 + θ := by linarith [hθ.1]
  have hw : (1 - θ) / (1 + θ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hθ.2) hsum, (div_lt_one hsum).mpr (by linarith [hθ.1])⟩
  refine ⟨hw, isMinOn_iff.mpr fun p hp => ?_⟩
  have h := fraction_bound hp hw (show 0 ≤ (1 + θ) / 3 by positivity)
  rw [show (1 - θ) / (1 + θ) * ((1 + θ) / 3) = (1 - θ) / 3 by
    field_simp [hsum.ne'],
    show (1 - (1 - θ) / (1 + θ)) * ((1 + θ) / 3) = 2 * θ / 3 by
      field_simp [hsum.ne']; ring] at h
  rw [localDelay_factor n β θ hv hw, localDelay_factor n β θ hv hp]
  exact div_le_div_of_nonneg_left (by positivity)
    (mul_pos (Real.rpow_pos_of_pos hp.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hp.2) _)) h

/-- **Cable-theory scaling at the minimum.** For a natural count `n`, positive `vₛ` and `β`,
and `θ = 1/2`, `p = 1/3` minimizes local delay. The optimal path length cubed (the volume)
is `3 n² vₛ`, the diameter cubed is `4 vₛ/3`, and the minimum delay is proportional to
`n^(2/3) vₛ^(1/6) / β` with the displayed constant for the normalized geometry. The count
zero gives the algebraic zero-length, zero-delay extension, not a physical circuit.

Sources: Q. Wen and D. B. Chklovskii, “Segregation of the Brain into Gray and White Matter:
A Design Minimizing Conduction Delays”, PLoS Comput. Biol. 1 (2005), e78, Eqs. (4)–(6), (33)–(37),
https://doi.org/10.1371/journal.pcbi.0010078. -/
theorem cable_scaling (n : ℕ) {vₛ β : ℝ} (hv : 0 < vₛ) (hβ : 0 < β) :
    IsMinOn (localDelay n vₛ β (1 / 2)) (Ioo 0 1) (1 / 3) ∧
    localPathLength n vₛ (1 / 3) ^ 3 = 3 * (n : ℝ) ^ 2 * vₛ ∧
    localDiameter vₛ (1 / 3) ^ 3 = 4 / 3 * vₛ ∧
    localDelay n vₛ β (1 / 2) (1 / 3) = ((n : ℝ) ^ (2 / 3 : ℝ) * vₛ ^ (1 / 6 : ℝ) / β) /
      ((1 / 3 : ℝ) ^ (1 / 6 : ℝ) * (2 / 3 : ℝ) ^ (1 / 3 : ℝ)) := by
  have hmin := (localDelay_minimum n hv hβ (θ := 1 / 2) ⟨by norm_num, by norm_num⟩).2
  norm_num at hmin
  have hroot : 0 ≤ vₛ / (1 / 3 : ℝ) := by positivity
  refine ⟨hmin, ?_, ?_, ?_⟩
  · rw [localPathLength, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n),
      ← Real.rpow_mul_natCast hroot]
    norm_num
    ring
  · rw [localDiameter, mul_pow, ← Real.rpow_mul_natCast hroot,
      ← Real.rpow_mul_natCast (show 0 ≤ 1 - (1 / 3 : ℝ) by norm_num)]
    norm_num
    ring
  · have hp : (1 / 3 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    rw [localDelay_factor n β (1 / 2) hv hp]
    norm_num

/-- **Thin- and thick-wire regimes in the branching model.** Let `n > 0` be the neuron count,
`vₛ > 0` the synapse volume, `β > 0` the speed coefficient and `0 < θ < 1` its exponent.
Write `d` and `t` for diameter and delay as functions of the nonwire fraction `p ∈ (0,1)`.
As `p → 1` from below, `d → 0` from above, `t/d^(-θ) → n^(2/3) vₛ^(1/3)/β`, and `t → +∞`.
As `p → 0` from above, `d → +∞`, `t/d^(1-θ) → n^(2/3)/β`, and again `t → +∞`.
The coefficients correspond to the normalized local geometry.

Sources: Q. Wen and D. B. Chklovskii, “Segregation of the Brain into Gray and White Matter:
A Design Minimizing Conduction Delays”, PLoS Comput. Biol. 1 (2005), e78, Results following
Eq. (3) and Eqs. (28)–(32), https://doi.org/10.1371/journal.pcbi.0010078. -/
theorem delay_limits {n : ℕ} (hn : 0 < n) {vₛ β θ : ℝ} (hv : 0 < vₛ) (hβ : 0 < β)
    (hθ : θ ∈ Ioo 0 1) :
    let d := localDiameter vₛ
    let t := localDelay n vₛ β θ
    Tendsto d (𝓝[<] 1) (𝓝[>] 0) ∧
      Tendsto (fun p => t p / d p ^ (-θ)) (𝓝[<] 1)
        (𝓝 ((n : ℝ) ^ (2 / 3 : ℝ) * vₛ ^ (1 / 3 : ℝ) / β)) ∧
      Tendsto t (𝓝[<] 1) atTop ∧
      Tendsto d (𝓝[>] 0) atTop ∧
      Tendsto (fun p => t p / d p ^ (1 - θ)) (𝓝[>] 0) (𝓝 ((n : ℝ) ^ (2 / 3 : ℝ) / β)) ∧
      Tendsto t (𝓝[>] 0) atTop := by
  dsimp only
  have he₁ : ∀ᶠ p in 𝓝[<] (1 : ℝ), p ∈ Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  have he₀ : ∀ᶠ p in 𝓝[>] (0 : ℝ), p ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hd (p : ℝ) (hp : p ∈ Ioo 0 1) : 0 < localDiameter vₛ p :=
    mul_pos (Real.rpow_pos_of_pos (div_pos hv hp.1) _) (Real.rpow_pos_of_pos (sub_pos.mpr hp.2) _)
  have hc : ContinuousAt (localDiameter vₛ) 1 := by
    unfold localDiameter
    fun_prop (disch := norm_num)
  have hd₁ : Tendsto (localDiameter vₛ) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, he₁.mono hd⟩
    simpa [localDiameter, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
      (hc.continuousWithinAt (s := Iio 1)).tendsto
  have hℓ : ContinuousAt (localPathLength n vₛ) 1 := by
    unfold localPathLength
    fun_prop (disch := norm_num)
  have hs : Tendsto (fun p => localPathLength n vₛ p / β) (𝓝[<] 1)
      (𝓝 ((n : ℝ) ^ (2 / 3 : ℝ) * vₛ ^ (1 / 3 : ℝ) / β)) := by
    simpa [localPathLength] using (hℓ.continuousWithinAt (s := Iio 1)).tendsto.div_const β
  have hx : Tendsto (fun p : ℝ => (1 - p) ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    have hc' : ContinuousAt (fun p : ℝ => (1 - p) ^ (2 / 3 : ℝ)) 0 := by fun_prop
    simpa using (hc'.continuousWithinAt (s := Ioi 0)).tendsto
  have hq : Tendsto (fun p : ℝ => vₛ / p) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hv
  have hd₀ : Tendsto (localDiameter vₛ) (𝓝[>] 0) atTop :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (1 / 3 : ℝ))).comp hq).atTop_mul_pos zero_lt_one hx
  have hb : Tendsto (fun p : ℝ => (n : ℝ) ^ (2 / 3 : ℝ) / (1 - p) ^ (2 / 3 : ℝ) / β)
      (𝓝[>] 0) (𝓝 ((n : ℝ) ^ (2 / 3 : ℝ) / β)) := by
    simpa using ((tendsto_const_nhds (x := (n : ℝ) ^ (2 / 3 : ℝ))).div hx one_ne_zero).div_const β
  have small (p : ℝ) (hp : p ∈ Ioo 0 1) : localDelay n vₛ β θ p =
      localPathLength n vₛ p / β * localDiameter vₛ p ^ (-θ) := by
    rw [localDelay, Real.rpow_neg (hd p hp).le]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have large (p : ℝ) (hp : p ∈ Ioo 0 1) : localDelay n vₛ β θ p =
      (n : ℝ) ^ (2 / 3 : ℝ) / (1 - p) ^ (2 / 3 : ℝ) / β * localDiameter vₛ p ^ (1 - θ) := by
    rw [localDelay, Real.rpow_sub (hd p hp), Real.rpow_one]
    have hw := (Real.rpow_pos_of_pos (sub_pos.mpr hp.2) (2 / 3 : ℝ)).ne'
    field_simp [hw, hβ.ne', (Real.rpow_pos_of_pos (hd p hp) θ).ne']
    simp only [localPathLength, localDiameter]
    ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨hd₁, hs.congr' ?_, ?_, hd₀, hb.congr' ?_, ?_⟩
  · filter_upwards [he₁] with p hp
    rw [small p hp, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (hd p hp) _).ne']
  · have ht := (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hθ.1)).comp hd₁
    exact (hs.pos_mul_atTop (by positivity) ht).congr' (he₁.mono fun p hp => (small p hp).symm)
  · filter_upwards [he₀] with p hp
    rw [large p hp, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (hd p hp) _).ne']
  · have ht := (tendsto_rpow_atTop (sub_pos.mpr hθ.2)).comp hd₀
    exact (hb.pos_mul_atTop (by positivity) ht).congr' (he₀.mono fun p hp => (large p hp).symm)

/-- **Global conduction delay is independent of axon diameter.** For `N` neurons each sending
one global axon, assume positive length `L`, diameter `D` and myelinated speed coefficient `B`.
Neglect local wiring volume: `V = k N L D²` and `L³ = g V`, where `g,k` are fixed nonnegative
geometric constants. Then `L = √(g k N) D` and the delay at speed `B D` is `√(g k N)/B`.
This is the global-only estimate, not a diameter independence claim after gray matter is added.

Sources: Q. Wen and D. B. Chklovskii, “Segregation of the Brain into Gray and White Matter:
A Design Minimizing Conduction Delays”, PLoS Comput. Biol. 1 (2005), e78, Eqs. (7)–(13),
https://doi.org/10.1371/journal.pcbi.0010078. -/
theorem global_scaling (N : ℕ) (g k : ℝ≥0) {L D V B : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hB : 0 < B) (hsize : L ^ 3 = g * V) (hvol : V = k * (N : ℝ) * L * D ^ 2) :
    L = √((g : ℝ) * k * N) * D ∧ L / (B * D) = √((g : ℝ) * k * N) / B := by
  have hsq : L ^ 2 = ((g : ℝ) * k * N) * D ^ 2 := by
    apply mul_left_cancel₀ hL.ne'
    calc
      L * L ^ 2 = L ^ 3 := by ring
      _ = _ := by rw [hsize, hvol]; ring
  have hs := Real.sq_sqrt (show 0 ≤ (g : ℝ) * k * N by positivity)
  have hlen : L = √((g : ℝ) * k * N) * D := by
    apply (sq_eq_sq₀ hL.le (mul_nonneg (Real.sqrt_nonneg _) hD.le)).mp
    rw [mul_pow, hs, hsq]
  exact ⟨hlen, by rw [hlen]; field_simp [hD.ne', hB.ne']⟩

end BrainWiring
