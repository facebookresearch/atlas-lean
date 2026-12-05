/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleTheoremTwo
public import MathlibExt.NumberTheory.LSeries.OesterleEulerFactorBound

/-!
# Oesterlé's Théorème 1 from Théorème 2 data

Given finitely many Théorème 2 data covering the fundamental discriminants at which `37` does not
split, with Euler factors of Proposition 2's shape at the primes of `P(d)`, there is `C` with
`ϑ(|D|) log |D| ≤ C h(D)` for every fundamental discriminant `D < 0`
(`MetaMathlibExt.OesterleFundamentalIdentity.oesterle_theorem_one_of_data`).
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Finset Complex Set
open scoped LSeries.notation

-- The factor `1 - ⌊2√p⌋/(p + 1)` of Oesterlé's product lies in `[0, 1]`.
private lemma theta_factor_mem (p : ℕ) :
    0 ≤ 1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1) ∧
      1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1) ≤ 1 := by
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hs0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hfl0 : (0 : ℝ) ≤ ⌊2 * Real.sqrt p⌋ := by
    exact_mod_cast Int.floor_nonneg.2 (by positivity)
  have hfl : (⌊2 * Real.sqrt p⌋ : ℝ) ≤ (p : ℝ) + 1 := by
    have h1 := Int.floor_le (2 * Real.sqrt p)
    have h2 : 2 * Real.sqrt p ≤ (p : ℝ) + 1 := by
      nlinarith [sq_nonneg (Real.sqrt p - 1), Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    linarith
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, div_le_one hp1]; exact hfl
  · have : 0 ≤ (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1) := div_nonneg hfl0 hp1.le
    linarith

-- Oesterlé's product `ϑ` is at most `1`, and at most `min(1, ∏ x_p)` when each factor is at most
-- `x_p`.
private lemma theta_le_min {P : Finset ℕ} {x : ℕ → ℝ}
    (hx : ∀ p ∈ P, 1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1) ≤ x p) :
    ∏ p ∈ P, (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) ≤ min 1 (∏ p ∈ P, x p) := by
  refine le_min (prod_le_one₀ (fun p _ => (theta_factor_mem p).1)
    (fun p _ => (theta_factor_mem p).2)) ?_
  exact prod_le_prod₀ (fun p _ => (theta_factor_mem p).1) hx


-- Proposition 2's local factor `1 + a/p + 1/p`, with `a` an integer and `|a| ≤ 2√p`, bounds the
-- factor of Oesterlé's product (by `oesterle_eulerFactor_norm_div_ge`).
private lemma theta_factor_le_of_eq {p : ℕ} (hp : p.Prime) {z : ℂ} {a : ℤ}
    (ha : |(a : ℝ)| ≤ 2 * Real.sqrt p) (hz : z = 1 + (a : ℂ) * (p : ℂ)⁻¹ + (p : ℂ)⁻¹) :
    1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1) ≤ ‖z‖ / (1 + (p : ℝ)⁻¹) := by
  have h := (oesterle_eulerFactor_norm_div_ge p hp).2 a ha
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq : (fun s : ℂ => 1 + (a : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s)) 1 = z := by
    rw [hz]
    have h1 : (p : ℂ) ^ (1 - 2 * (1 : ℂ)) = (p : ℂ)⁻¹ := by
      rw [show (1 : ℂ) - 2 * 1 = -1 by norm_num, Complex.cpow_neg_one]
    have h2 : (p : ℂ) ^ (-(1 : ℂ)) = (p : ℂ)⁻¹ := Complex.cpow_neg_one _
    simp only [h1, h2]
  rwa [heq] at h

-- The core of Théorème 1: Oesterlé's product times `log |D|` is at most `C h(D)`, given, for each
-- non-split `D` with `|D| > 4`, a bound from one of finitely many Théorème 2 data.
private lemma theorem_one_core {ι : Type*} [Finite ι] (c : ι → ℝ)
    (hdata : ∀ D : ℤ, ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D →
      4 < D.natAbs → kroneckerSym D 37 ≠ 1 → ∃ i : ι, ∃ x : ℕ → ℝ,
        (∀ p ∈ D.natAbs.primeFactors.erase (D.natAbs.primeFactors.sup id),
          1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1) ≤ x p) ∧
        min 1 (∏ p ∈ D.natAbs.primeFactors.erase (D.natAbs.primeFactors.sup id), x p) *
          Real.log D.natAbs ≤ c i * gaussClassNumber D) :
    ∃ C : ℝ, ∀ D : ℤ, ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D →
      (∏ p ∈ D.natAbs.primeFactors.erase (D.natAbs.primeFactors.sup id),
        (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1))) * Real.log D.natAbs ≤
        C * gaussClassNumber D := by
  have := Fintype.ofFinite ι
  obtain ⟨C', -, HC⟩ := exists_closingPrimes_bounds
  set C₀ := Real.log 37 + Real.log 4 with hC₀
  have hl37 : 0 ≤ Real.log 37 := Real.log_nonneg (by norm_num)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨C₀ + ∑ i, |c i|, fun D hD => ?_⟩
  set d := D.natAbs with hddef
  set Pd := d.primeFactors.erase (d.primeFactors.sup id) with hPd
  set θ := ∏ p ∈ Pd, (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) with hθ
  set h := gaussClassNumber D with hhdef
  have hneg : D < 0 := hD.1
  have hDd : D = -(d : ℤ) := by rw [hddef]; omega
  have hD' : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant
      (-(d : ℤ)) := hDd ▸ hD
  obtain ⟨hh, -⟩ := HC d hD'
  have hhR : (1 : ℝ) ≤ h := by rw [hhdef, hDd]; exact_mod_cast hh
  have hd1 : 1 ≤ d := by omega
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
  have hθ1 : θ ≤ 1 := prod_le_one₀ (fun p _ => (theta_factor_mem p).1)
    (fun p _ => (theta_factor_mem p).2)
  have hθ0 : 0 ≤ θ := prod_nonneg fun p _ => (theta_factor_mem p).1
  have hsum : 0 ≤ ∑ i, |c i| := sum_nonneg fun i _ => abs_nonneg _
  have hci : ∀ i, c i ≤ ∑ j, |c j| := fun i =>
    (le_abs_self _).trans (single_le_sum (fun j _ => abs_nonneg (c j)) (mem_univ i))
  -- `θ log d ≤ log d`
  have hθl : θ * Real.log d ≤ Real.log d := by nlinarith
  by_cases h37 : kroneckerSym D 37 = 1
  · -- the split case: `37^h ≥ d/4`
    have hspl :=
      natAbs_le_four_mul_pow_gaussClassNumber_of_neg_of_emod_four_of_prime_of_kroneckerSym_eq_one
        hneg
        (ImaginaryQuadraticDiscriminant.isFundamentalImaginaryQuadraticDiscriminant_isImaginary
          hD).2 (by decide : Nat.Prime 37) h37
    have hlog : Real.log d ≤ Real.log 4 + h * Real.log 37 := by
      have h0 : (0 : ℝ) < d := by exact_mod_cast hd1
      have : (d : ℝ) ≤ 4 * 37 ^ h := by exact_mod_cast hspl
      calc Real.log d ≤ Real.log (4 * 37 ^ h) := Real.log_le_log h0 this
        _ = Real.log 4 + h * Real.log 37 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    calc θ * Real.log d ≤ Real.log d := hθl
      _ ≤ Real.log 4 + h * Real.log 37 := hlog
      _ ≤ C₀ * h := by nlinarith
      _ ≤ (C₀ + ∑ i, |c i|) * h := by nlinarith
  · by_cases hd4 : 4 < d
    · obtain ⟨i, x, hx, hb⟩ := hdata D hD hd4 h37
      calc θ * Real.log d ≤ min 1 (∏ p ∈ Pd, x p) * Real.log d :=
            mul_le_mul_of_nonneg_right (theta_le_min hx) hlogd
        _ ≤ c i * h := hb
        _ ≤ (C₀ + ∑ i, |c i|) * h := by nlinarith [hci i]
    · -- `d ≤ 4`
      have hlog4 : Real.log d ≤ Real.log 4 :=
        Real.log_le_log (by exact_mod_cast hd1) (by exact_mod_cast (show d ≤ 4 by omega))
      calc θ * Real.log d ≤ Real.log 4 := hθl.trans hlog4
        _ ≤ C₀ * h := by nlinarith
        _ ≤ (C₀ + ∑ i, |c i|) * h := by nlinarith


/-- **Oesterlé's class number bound up to a constant, from Théorème 2 data.** Suppose given finitely
many data `(M_i, Ψ_i)`, `i ∈ ι`, each satisfying the conditions on `M` and `Ψ = ∑ ψ_n n^{-s}` of
Oesterlé's Théorème 2 ((C1) for `Ψ`, and (C4) with a simple zero at `1`), and suppose that for
every fundamental discriminant `-d` with `d > 4` at which `37` does not split (`χ_{-d}(37) ≠ 1`,
that is `χ_{-d}(-37) ≠ -1`) one of the data and a series `G = ∏_p G_p` satisfy Théorème 2's
conditions (C1)–(C3), with Euler factors at the primes `p` of `P(d)` of the form
`G_p(1) = 1 + a/p + 1/p` for an integer `a` with `|a| ≤ 2√p` (as for the newform of an elliptic
curve over `ℚ`, Oesterlé's Proposition 2). Then there is `C` such that for every fundamental
discriminant `D < 0`, `ϑ(|D|) log |D| ≤ C h(D)`, where
`ϑ(d) = ∏_{p ∈ P(d)} (1 - ⌊2√p⌋/(p + 1))` and `P(d)` is the set of primes dividing `d` other than
the largest one.

The split discriminants are handled by `37^{h(D)} ≥ |D|/4`, the discriminants `-3` and `-4` by
`h(D) ≥ 1`, and the others by Théorème 2 for the datum, with
`min(1, ∏ |G_p(1)|/(1 + p^{-1})) ≥ ϑ(d)` by the bound for Oesterlé's Euler factor. This is
Oesterlé's Théorème 1 (without its effectivity clause) under the hypothesis that such data exist,
which Oesterlé obtains from Gross–Zagier's newform `f₁` and its twists.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, Théorème 1 (p. 310) and its proof in §4.3
(pp. 320–321), with §1.4 a) (p. 312), §4.1, Proposition 2 (p. 319), and Théorème 2 (p. 318). -/
theorem oesterle_theorem_one_of_data {ι : Type*} [Finite ι] (M : ι → ℝ) (ψ : ι → ℕ → ℂ)
    (hM : ∀ i, 0 < M i)
    (hC1ψ : ∀ i, ∀ n : ℕ, n ≠ 0 → ‖ψ i n‖ ≤ √(n : ℝ) * zetaTwoSqCoeffs n)
    (hC4 : ∀ i, ∃ (V : Set ℂ) (Ψ' : ℂ → ℂ), IsOpen V ∧ {s : ℂ | 1 ≤ s.re} ⊆ V ∧
      DifferentiableOn ℂ Ψ' V ∧ (∀ s : ℂ, 1 < s.re → Ψ' s = LSeries (ψ i) s) ∧
      RapidDecayInStrips (fun s => (M i : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1) ∧
      Ψ' 1 = 0 ∧ deriv Ψ' 1 ≠ 0)
    (hG : ∀ d : ℕ,
      ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-(d : ℤ)) →
      4 < d → kroneckerSym (-(d : ℤ)) 37 ≠ 1 →
      ∃ (i : ι) (g α β α' β' : ℕ → ℂ) (F : ℂ → ℂ),
        (∀ n : ℕ, n ≠ 0 → ‖g n‖ ≤ √(n : ℝ) *
          ((AbsMoebiusKronecker.nu (-(d : ℤ)) ⍟ AbsMoebiusKronecker.nu (-(d : ℤ))) n : ℝ)) ∧
        (∀ s : ℂ, 3 / 2 < s.re →
          HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s)) ∧
        (∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p) ∧
        Differentiable ℂ F ∧
        (∀ s : ℂ, 3 / 2 < s.re → F s =
          ((d : ℝ) : ℂ) ^ s * ((M i : ℂ) ^ s * Gamma s ^ 2) * LSeries (ψ i) s * LSeries g s) ∧
        RapidDecayInStrips F univ ∧ (∀ s, F (2 - s) = F s) ∧
        (∀ k < 3, iteratedDeriv k F 1 = 0) ∧
        ∀ p ∈ d.primeFactors.erase (d.primeFactors.sup id), ∃ a : ℤ,
          |(a : ℝ)| ≤ 2 * Real.sqrt p ∧
          eulerFactor α β α' β' p 1 = 1 + (a : ℂ) * (p : ℂ)⁻¹ + (p : ℂ)⁻¹) :
    ∃ C : ℝ, ∀ D : ℤ, ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D →
      (∏ p ∈ D.natAbs.primeFactors.erase (D.natAbs.primeFactors.sup id),
        (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1))) * Real.log D.natAbs ≤
        C * gaussClassNumber D := by
  have hc := fun i => oesterle_theorem_two (hM i) (hC1ψ i) (hC4 i)
  choose c _ hc using hc
  refine theorem_one_core c fun D hD hd4 h37 => ?_
  set d := D.natAbs with hddef
  have hDd : D = -(d : ℤ) := by rw [hddef]; have := hD.1; omega
  rw [hDd] at hD h37 ⊢
  obtain ⟨i, g, α, β, α', β', F, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hG d hD hd4 h37
  refine ⟨i, fun p => ‖eulerFactor α β α' β' p 1‖ / (1 + (p : ℝ)⁻¹), fun p hp => ?_, ?_⟩
  · obtain ⟨a, ha, heq⟩ := h9 p hp
    exact theta_factor_le_of_eq
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)) ha heq
  · exact hc i d hD hd4 g α β α' β' F h1 h2 h3 h4 h5 h6 h7 h8

end OesterleFundamentalIdentity
end MetaMathlibExt
