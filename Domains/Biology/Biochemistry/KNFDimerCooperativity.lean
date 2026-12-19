/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cooperativity sign criterion and Hill coefficient of the KNF dimer

For the Koshland–Némethy–Filmer dimer with binding polynomial `1 + 2 a x + b x²`,
`knfDimer_cooperativity` computes the excess of the occupancy variance over the binomial variance,
decides the sign of cooperativity by comparing `K_BB` with `K_AB²`, and computes the half-saturation
point and the Hill coefficient there.
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.KNFDimerCooperativity

/-- **Cooperativity sign criterion and Hill coefficient of the KNF dimer.** Let
`K_s, K_t, K_AB, K_BB > 0`, `a = K_s K_t K_AB`, `b = K_s² K_t² K_BB`, and let
`P(x) = 1 + 2 a x + b x²` be the KNF dimer binding polynomial. For `x > 0` let the bound-ligand
count `i ∈ {0, 1, 2}` have weights `(1, 2 a x, b x²) / P(x)`, with mean `E[i]`, second moment
`E[i²]` and variance `Var(i) = E[i²] - E[i]²`; let `Y(x) = E[i] / 2` be the fractional saturation
and `n_H(x) = Var(i) / (2 Y(x) (1 - Y(x)))` the local Hill slope. Then, for every `x > 0`:

1. `Var(i) - 2 Y (1 - Y) = 2 x² (b - a²) / P(x)² = 2 x² K_s² K_t² (K_BB - K_AB²) / P(x)²`;
2. `n_H(x) > 1` if and only if `K_BB > K_AB²`, `n_H(x) = 1` if and only if `K_BB = K_AB²`, and
   `n_H(x) < 1` if and only if `K_BB < K_AB²`;
3. `Y(x) = 1/2` if and only if `x = x_{1/2} = b^{-1/2} = (K_s K_t √K_BB)⁻¹`, and
   `n_H(x_{1/2}) = 2 / (1 + K_AB / √K_BB)`, which lies in `(0, 2)`.

Source: D. E. Koshland, G. Némethy and D. Filmer, "Comparison of Experimental Binding Data and
Theoretical Models in Proteins Containing Subunits", Biochemistry 5(1) (1966), 365–385,
https://doi.org/10.1021/bi00865a047, "Sequential Model". -/
theorem knfDimer_cooperativity {Ks Kt KAB KBB : ℝ} (hs : 0 < Ks) (ht : 0 < Kt) (hAB : 0 < KAB)
    (hBB : 0 < KBB) :
    let a := Ks * Kt * KAB
    let b := Ks ^ 2 * Kt ^ 2 * KBB
    let P : ℝ → ℝ := fun x => 1 + 2 * a * x + b * x ^ 2
    let mean : ℝ → ℝ := fun x => (0 * 1 + 1 * (2 * a * x) + 2 * (b * x ^ 2)) / P x
    let second : ℝ → ℝ := fun x => (0 ^ 2 * 1 + 1 ^ 2 * (2 * a * x) + 2 ^ 2 * (b * x ^ 2)) / P x
    let var : ℝ → ℝ := fun x => second x - mean x ^ 2
    let Y : ℝ → ℝ := fun x => mean x / 2
    let nH : ℝ → ℝ := fun x => var x / (2 * Y x * (1 - Y x))
    (∀ x : ℝ, 0 < x →
      var x - 2 * Y x * (1 - Y x) = 2 * x ^ 2 * (b - a ^ 2) / P x ^ 2 ∧
      var x - 2 * Y x * (1 - Y x) = 2 * x ^ 2 * Ks ^ 2 * Kt ^ 2 * (KBB - KAB ^ 2) / P x ^ 2) ∧
    (∀ x : ℝ, 0 < x →
      (1 < nH x ↔ KAB ^ 2 < KBB) ∧ (nH x = 1 ↔ KBB = KAB ^ 2) ∧ (nH x < 1 ↔ KBB < KAB ^ 2)) ∧
    (∀ x : ℝ, 0 < x → (Y x = 1 / 2 ↔ x = 1 / √b)) ∧ 1 / √b = 1 / (Ks * Kt * √KBB) ∧
    nH (1 / √b) = 2 / (1 + KAB / √KBB) ∧ 0 < nH (1 / √b) ∧ nH (1 / √b) < 2 := by
  intro a b P mean second var Y nH
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hP (x : ℝ) (hx : 0 < x) : 0 < P x := by simp only [P]; positivity
  -- The variance excess.
  have hexcess (x : ℝ) (hx : 0 < x) :
      var x - 2 * Y x * (1 - Y x) = 2 * x ^ 2 * (b - a ^ 2) / P x ^ 2 := by
    have := hP x hx
    simp only [var, second, mean, Y]
    field_simp
    simp only [P]
    ring
  have hba : b - a ^ 2 = Ks ^ 2 * Kt ^ 2 * (KBB - KAB ^ 2) := by simp only [a, b]; ring
  -- The binomial variance `2 Y (1 - Y)` is positive.
  have hD (x : ℝ) (hx : 0 < x) : 0 < 2 * Y x * (1 - Y x) := by
    have hPx := hP x hx
    have hY : Y x = (a * x + b * x ^ 2) / P x := by
      simp only [Y, mean]
      field_simp
      ring
    have h1Y : 1 - Y x = (1 + a * x) / P x := by
      rw [hY]
      field_simp
      simp only [P]
      ring
    rw [h1Y, hY]
    positivity
  have hKK : 0 < Ks ^ 2 * Kt ^ 2 := by positivity
  have hsign (x : ℝ) (hx : 0 < x) :
      (0 < var x - 2 * Y x * (1 - Y x) ↔ KAB ^ 2 < KBB) ∧
      (var x - 2 * Y x * (1 - Y x) = 0 ↔ KBB = KAB ^ 2) ∧
      (var x - 2 * Y x * (1 - Y x) < 0 ↔ KBB < KAB ^ 2) := by
    have hpos : 0 < 2 * x ^ 2 / P x ^ 2 := by have := hP x hx; positivity
    have hE : var x - 2 * Y x * (1 - Y x) =
        2 * x ^ 2 / P x ^ 2 * (Ks ^ 2 * Kt ^ 2) * (KBB - KAB ^ 2) := by
      rw [hexcess x hx, hba]
      ring
    rw [hE]
    have hc : 0 < 2 * x ^ 2 / P x ^ 2 * (Ks ^ 2 * Kt ^ 2) := mul_pos hpos hKK
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra hn
      have hn := not_lt.mp hn
      nlinarith
    · nlinarith
    · rcases mul_eq_zero.mp h with h | h
      · linarith
      · linarith
    · rw [h, sub_self, mul_zero]
    · by_contra hn
      have hn := not_lt.mp hn
      nlinarith
    · nlinarith
  -- The half-saturation point.
  have hsb : √b = Ks * Kt * √KBB := by
    simp only [b]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hs.le, Real.sqrt_sq ht.le]
  have hsqb : 0 < √b := Real.sqrt_pos.mpr hb
  have hsq : √b ^ 2 = b := Real.sq_sqrt hb.le
  have hhalf (x : ℝ) (hx : 0 < x) : Y x = 1 / 2 ↔ x = 1 / √b := by
    have hPx := hP x hx
    have hY : Y x = 1 / 2 ↔ b * x ^ 2 = 1 := by
      simp only [Y, mean]
      rw [div_div, div_eq_iff (by positivity)]
      simp only [P]
      constructor <;> intro h <;> linarith
    rw [hY]
    constructor
    · intro h
      have hx2 : (x * √b) ^ 2 = 1 := by rw [mul_pow, hsq]; linarith
      have hxs : x * √b = 1 := by
        have h0 : 0 < x * √b := by positivity
        nlinarith
      field_simp
      linarith
    · intro h
      rw [h, div_pow, hsq]
      field_simp
  -- The Hill coefficient at half saturation.
  have hnH : nH (1 / √b) = 2 / (1 + a / √b) := by
    have hx : 0 < 1 / √b := by positivity
    have hY : Y (1 / √b) = 1 / 2 := (hhalf _ hx).mpr rfl
    simp only [nH]
    rw [hY]
    simp only [var, second, mean, P]
    rw [div_pow, hsq]
    field_simp
    ring
  have haKK : a / √b = KAB / √KBB := by
    rw [hsb]
    simp only [a]
    have : 0 < √KBB := Real.sqrt_pos.mpr hBB
    field_simp
  refine ⟨fun x hx => ⟨hexcess x hx, by rw [hexcess x hx, hba]; ring⟩, fun x hx => ?_,
    hhalf, by rw [hsb], by rw [hnH, haKK], ?_, ?_⟩
  · -- `n_H = Var / (2 Y (1 - Y))` compared with `1`.
    have hDx := hD x hx
    obtain ⟨h1, h2, h3⟩ := hsign x hx
    simp only [nH]
    refine ⟨?_, ?_, ?_⟩
    · rw [one_lt_div hDx, ← h1]
      constructor <;> intro h <;> linarith
    · rw [div_eq_one_iff_eq hDx.ne', ← h2]
      constructor <;> intro h <;> linarith
    · rw [div_lt_one hDx, ← h3]
      constructor <;> intro h <;> linarith
  · rw [hnH]
    have : 0 < a / √b := by positivity
    positivity
  · rw [hnH]
    have : 0 < a / √b := by positivity
    rw [div_lt_iff₀ (by positivity)]
    linarith

end Domains.Biology.Biochemistry.KNFDimerCooperativity
