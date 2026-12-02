/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Idealized exponential PCR amplification

In the idealized model of the polymerase chain reaction, every cycle multiplies the amount of
amplicon by the same PCR efficiency `E`, the fold increase per cycle, with `1 ≤ E ≤ 2` (`E = 2`
is exact doubling, 100% efficiency). From a starting amount `N₀ > 0`, measured in copies or any
unit proportional to them, the amount after `c` cycles is `N₀ E ^ c`. Extending `c` to real
values, the threshold cycle `C_t` at which a threshold `N_t ≥ N₀` is reached is
`log (N_t / N₀) / log E` for `E > 1`; the threshold cycles of two templates amplified with the
same efficiency give the ratio of their starting amounts as `E ^ ΔC_t`; and in a dilution series
`C_t` is affine in `log₁₀ N₀` with slope `-1 / log₁₀ E`. The model holds for data only over the
exponential phase of a reaction.

## Main results

* `idealized_pcr_amplification`: the amount after `c` cycles, the threshold cycle, the ratio of
  starting amounts with a common efficiency and with two efficiencies, and the slope of a
  dilution series.

## References

* J. M. Ruijter, C. Ramakers, W. M. H. Hoogaars, Y. Karlen, O. Bakker, M. J. B. van den Hoff
  and A. F. M. Moorman, "Amplification efficiency: linking baseline and bias in the analysis of
  quantitative PCR data", *Nucleic Acids Research* 37(6) (2009), e45, Box 1, Equations 1, 2,
  3A–3D and 5. https://doi.org/10.1093/nar/gkp045
* M. W. Pfaffl, "A new mathematical model for relative quantification in real-time RT–PCR",
  *Nucleic Acids Research* 29(9) (2001), e45, Results, "Real-time PCR amplification efficiencies
  and linearity". https://doi.org/10.1093/nar/29.9.e45
-/

namespace Domains.Biology.Biochemistry.PCRAmplification

/-- **Idealized exponential PCR amplification** (Ruijter et al. 2009, Box 1, Equations 1, 2,
3A–3D and 5; Pfaffl 2001, Results). Let `N₀ > 0` be the starting amount of a target sequence, in
copies or any unit proportional to them, and `E`, with `1 ≤ E ≤ 2`, the PCR efficiency, the fold
increase of amplicon per cycle, and let the amounts follow `N 0 = N₀` and `N (c + 1) = E N c`
for cycle numbers `c`; for real `c ≥ 0` the amount is extended by `N(c) = N₀ E ^ c`
(`Real.rpow`). Then:

1. `N c = N₀ E ^ c` for every cycle number `c`, and for `E = 2`, `N c = 2 ^ c N₀`;
2. if `E > 1` and `N_t ≥ N₀`, there is a unique real `c ≥ 0` with `N₀ E ^ c = N_t`, the threshold
   cycle `C_t`, and `C_t = log (N_t / N₀) / log E`, equivalently `N₀ = N_t E ^ (-C_t)`;
3. for two templates A and B with starting amounts `N₀A, N₀B > 0` in one common unit, amplified
   with the same efficiency `E > 1` and read at the same threshold `N_t`, with threshold cycles
   `C_tA, C_tB ≥ 0`, `N₀A / N₀B = E ^ (C_tB - C_tA)`. With different efficiencies `E_A ≠ E_B`,
   each in `(1, 2]`, under the same conditions, `N₀A / N₀B = E_B ^ C_tB / E_A ^ C_tA`, and this
   is not `E ^ (C_tB - C_tA)` for any single `E` in general: for every such pair there are
   starting amounts, a threshold and threshold cycles (`N₀A = 1 / E_A`, `N₀B = 1 / E_B`,
   `N_t = 1`, `C_tA = C_tB = 1`) for which no real `E` gives the ratio;
4. for a dilution series of one template at fixed `E > 1` and threshold `N_t`, the threshold
   cycle `C_t` of each starting amount `M > 0` is `a + s log₁₀ M` for one constant `a`, with slope
   `s = -1 / log₁₀ E`, so `E = 10 ^ (-1 / s)`.

Here `log` is `Real.log`, `log₁₀` is `Real.logb 10`, and real powers are `Real.rpow`. -/
public theorem idealized_pcr_amplification {N₀ E : ℝ} {N : ℕ → ℝ} (hN₀ : 0 < N₀)
    (hE : E ∈ Set.Icc (1 : ℝ) 2) (h0 : N 0 = N₀) (hstep : ∀ c, N (c + 1) = E * N c) :
    ((∀ c : ℕ, N c = N₀ * E ^ c) ∧ (E = 2 → ∀ c : ℕ, N c = 2 ^ c * N₀)) ∧
      (∀ Nt : ℝ, 1 < E → N₀ ≤ Nt →
        (∃! c : ℝ, 0 ≤ c ∧ N₀ * E ^ c = Nt) ∧
          ∀ c : ℝ, 0 ≤ c → N₀ * E ^ c = Nt →
            c = Real.log (Nt / N₀) / Real.log E ∧ N₀ = Nt * E ^ (-c)) ∧
      ((∀ N₀A N₀B Nt CtA CtB : ℝ, 1 < E → 0 < N₀A → 0 < N₀B →
          0 ≤ CtA → N₀A * E ^ CtA = Nt → 0 ≤ CtB → N₀B * E ^ CtB = Nt →
          N₀A / N₀B = E ^ (CtB - CtA)) ∧
        ∀ EA EB : ℝ, 1 < EA → EA ≤ 2 → 1 < EB → EB ≤ 2 → EA ≠ EB →
          (∀ N₀A N₀B Nt CtA CtB : ℝ, 0 < N₀A → 0 < N₀B →
            0 ≤ CtA → N₀A * EA ^ CtA = Nt → 0 ≤ CtB → N₀B * EB ^ CtB = Nt →
            N₀A / N₀B = EB ^ CtB / EA ^ CtA) ∧
          ∃ N₀A N₀B Nt CtA CtB : ℝ, 0 < N₀A ∧ 0 < N₀B ∧
            0 ≤ CtA ∧ N₀A * EA ^ CtA = Nt ∧ 0 ≤ CtB ∧ N₀B * EB ^ CtB = Nt ∧
            ∀ E' : ℝ, N₀A / N₀B ≠ E' ^ (CtB - CtA)) ∧
      (∀ Nt : ℝ, 1 < E → ∃ a s : ℝ, s = -1 / Real.logb 10 E ∧
        (∀ M c : ℝ, 0 < M → 0 ≤ c → M * E ^ c = Nt → c = a + s * Real.logb 10 M) ∧
        E = (10 : ℝ) ^ (-1 / s)) := by
  -- A solution `c` of `M F ^ c = Nt` is a quotient of logarithms, and it determines `M`.
  have hsol : ∀ {M F Nt c : ℝ}, 0 < M → 1 < F → M * F ^ c = Nt →
      c = Real.log (Nt / M) / Real.log F := by
    intro M F Nt c hM hF h
    have hlog : 0 < Real.log F := Real.log_pos hF
    rw [eq_div_iff hlog.ne', ← h, mul_div_cancel_left₀ _ hM.ne',
      Real.log_rpow (by linarith)]
  have hinv : ∀ {M F Nt c : ℝ}, 0 < F → M * F ^ c = Nt → M = Nt / F ^ c := by
    intro M F Nt c hF h
    rw [← h, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hF c).ne']
  have hE₀ : 0 < E := by linarith [hE.1]
  -- Item 1, by induction on the cycle number.
  have hN : ∀ c : ℕ, N c = N₀ * E ^ c := by
    intro c
    induction c with
    | zero => simp [h0]
    | succ c ih => rw [hstep, ih, pow_succ]; ring
  refine ⟨⟨hN, fun h2 c ↦ ?_⟩, fun Nt h1E hNt ↦ ?_, ⟨?_, ?_⟩, fun Nt h1E ↦ ?_⟩
  · rw [hN, h2, mul_comm]
  · -- Item 2: the threshold cycle is `log (Nt / N₀) / log E`.
    have hlog : 0 < Real.log E := Real.log_pos h1E
    have hval : N₀ * E ^ (Real.log (Nt / N₀) / Real.log E) = Nt := by
      rw [Real.rpow_def_of_pos hE₀, mul_div_cancel₀ _ hlog.ne',
        Real.exp_log (div_pos (by linarith) hN₀)]
      field_simp
    have hnonneg : 0 ≤ Real.log (Nt / N₀) / Real.log E :=
      div_nonneg (Real.log_nonneg ((one_le_div hN₀).2 hNt)) hlog.le
    refine ⟨⟨_, ⟨hnonneg, hval⟩, fun c hc ↦ hsol hN₀ h1E hc.2⟩,
      fun c _ hc ↦ ⟨hsol hN₀ h1E hc, ?_⟩⟩
    rw [Real.rpow_neg hE₀.le, ← div_eq_mul_inv]
    exact hinv hE₀ hc
  · -- Item 3, one efficiency: `N₀ = Nt / E ^ C_t` for both templates.
    intro N₀A N₀B Nt CtA CtB _ hA hB _ hCA _ hCB
    have hNt : 0 < Nt := hCA ▸ mul_pos hA (Real.rpow_pos_of_pos hE₀ CtA)
    rw [hinv hE₀ hCA, hinv hE₀ hCB, Real.rpow_sub hE₀]
    have := Real.rpow_pos_of_pos hE₀ CtA
    have := Real.rpow_pos_of_pos hE₀ CtB
    field_simp
  · -- Item 3, two efficiencies, and a witness for each pair: one cycle each from `1 / E`.
    intro EA EB hEA _ hEB _ hne
    have hEA₀ : 0 < EA := by linarith
    have hEB₀ : 0 < EB := by linarith
    refine ⟨fun N₀A N₀B Nt CtA CtB hA _ _ hCA _ hCB ↦ ?_, 1 / EA, 1 / EB, 1, 1, 1, by positivity,
      by positivity, zero_le_one, by rw [Real.rpow_one]; field_simp, zero_le_one,
      by rw [Real.rpow_one]; field_simp, fun E' ↦ ?_⟩
    · have hNt : 0 < Nt := hCA ▸ mul_pos hA (Real.rpow_pos_of_pos hEA₀ CtA)
      rw [hinv hEA₀ hCA, hinv hEB₀ hCB]
      have := Real.rpow_pos_of_pos hEA₀ CtA
      have := Real.rpow_pos_of_pos hEB₀ CtB
      field_simp
    · rw [sub_self, Real.rpow_zero, Ne, div_eq_one_iff_eq (by positivity), one_div, one_div,
        inv_inj]
      exact hne
  · -- Item 4: `C_t = log₁₀ Nt / log₁₀ E - log₁₀ M / log₁₀ E`.
    have hL : 0 < Real.logb 10 E := Real.logb_pos (by norm_num) h1E
    refine ⟨Real.logb 10 Nt / Real.logb 10 E, -1 / Real.logb 10 E, rfl, fun M c hM _ hc ↦ ?_, ?_⟩
    · have hNt : 0 < Nt := hc ▸ mul_pos hM (Real.rpow_pos_of_pos hE₀ c)
      rw [hsol hM h1E hc, Real.log_div hNt.ne' hM.ne']
      simp only [Real.logb]
      have : 0 < Real.log E := Real.log_pos h1E
      have : 0 < Real.log 10 := Real.log_pos (by norm_num)
      field_simp
      ring
    · rw [show -1 / (-1 / Real.logb 10 E) = Real.logb 10 E by field_simp,
        Real.rpow_logb (by norm_num) (by norm_num) hE₀]

end Domains.Biology.Biochemistry.PCRAmplification
