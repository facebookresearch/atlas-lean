/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula

/-!
# Catalan numbers times the shifted companion Lucas sequence

For integers `P` and `Q` with `Q ≠ 0`, the generating series of `Cₙ Vₙ₊₁(P, Q)`
satisfies the squared form of Kruchinin and Perminova's Corollary 4 over `ℚ⟦X⟧`,
given a series `S` with constant coefficient `1` and square `1 - 4 P X + 16 Q X²`.
The proof applies Binet's formula over `ℂ` (also for a double root) and uses the
Catalan quadratic equation to identify the two formal square-root factors of `S`.

## References

* Vladimir V. Kruchinin and Maria Y. Perminova,
  *Identities and Hadamard Product of the Generalized Fibonacci, Lucas, Catalan,
  and Harmonic Numbers*,
  Journal of Integer Sequences 28 (2025), Article 25.8.8, §4, Corollary 4, pp. 13–14.
  <https://cs.uwaterloo.ca/journals/JIS/VOL28/Perminova/perm3.html>
* Paul Barry and Arnauld Mesinga Mwafise,
  *Classical and Semi-Classical Orthogonal Polynomials Defined by Riordan Arrays,
  and Their Moment Sequences*,
  Journal of Integer Sequences 21 (2018), Article 18.1.5, §8, pp. 21–22.
  <https://cs.uwaterloo.ca/journals/JIS/VOL21/Barry/barry362.html>
  The published argument uses their shifted Fibonacci product formula; the proof here instead
  works directly with the two roots of the Lucas characteristic polynomial.
-/

namespace MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted

open PowerSeries

private noncomputable def scaledCatalan (z : ℂ) : PowerSeries ℂ :=
  rescale z (map (Nat.castRingHom ℂ) catalanSeries)

private noncomputable def catalanRoot (z : ℂ) : PowerSeries ℂ :=
  1 - 2 * C z * X * scaledCatalan z

private theorem catalanRoot_constantCoeff (z : ℂ) : constantCoeff (catalanRoot z) = 1 := by
  simp [catalanRoot]

private theorem catalanRoot_sq (z : ℂ) : catalanRoot z ^ 2 = 1 - 4 * C z * X := by
  have h : scaledCatalan z ^ 2 * (C z * X) + 1 = scaledCatalan z := by
    simpa only [scaledCatalan, map_add, map_mul, map_pow, map_one, map_X, rescale_X] using
      congrArg (fun A => rescale z (map (Nat.castRingHom ℂ) A)) catalanSeries_sq_mul_X_add_one
  unfold catalanRoot
  linear_combination 4 * C z * X * h

/-- **Corollary 4** (integer specialization): with `a = P`,
`b = -Q`, `V₂(x) = ∑_n C_n L_{n+1} x ^ n` satisfies
`V₂(x) = (1 - √((1 - 2 a x + √(1 - 4 a x - 16 b x²)) / 2)) / x`.

Source: Vladimir V. Kruchinin and Maria Y. Perminova,
"Identities and Hadamard Product of the Generalized
Fibonacci, Lucas, Catalan, and Harmonic Numbers",
Journal of Integer Sequences 28 (2025), Article 25.8.8, Corollary 4 (`jis-2025-25.8.8-cor-4`).
Stated over
`ℚ⟦X⟧` with `S` the square root of `1 - 4 a X - 16 b X²` with
constant term `1`; the outer square root is removed by
squaring `1 - X V₂` (both sides have constant term `1`). -/
public theorem catalan_mul_lucasV_succ_powerSeries
    (params : MetaMathlibExt.LucasSequenceParams) (S : PowerSeries ℚ)
    (hS0 : PowerSeries.constantCoeff S = 1)
    (hS : S ^ 2 = 1 - PowerSeries.C (4 * (params.p : ℚ)) * PowerSeries.X +
      PowerSeries.C (16 * (params.q : ℚ)) * PowerSeries.X ^ 2) :
    2 * (1 - PowerSeries.X *
        PowerSeries.mk
            (fun n => ((catalan n : ℚ) * (MetaMathlibExt.lucasV params (n + 1) : ℚ)))) ^ 2 =
      1 - PowerSeries.C (2 * (params.p : ℚ)) * PowerSeries.X + S := by
  let f := Rat.castHom ℂ
  let S' := map f S
  let F := map f (mk fun n => (catalan n : ℚ) * (MetaMathlibExt.lucasV params (n + 1) : ℚ))
  have hS'0 : constantCoeff S' = 1 := by
    change constantCoeff (map f S) = 1
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hS0, map_one]
  have hcast (n : ℤ) : f (n : ℚ) = (n : ℂ) := map_intCast f n
  have hS' : S' ^ 2 = 1 - 4 * C (params.p : ℂ) * X + 16 * C (params.q : ℂ) * X ^ 2 := by
    simpa only [S', map_pow, map_add, map_sub, map_one, map_mul, map_C, map_X, map_ofNat,
      hcast] using congrArg (map f) hS
  apply map_injective f (RingHom.injective f)
  simp only [map_mul, map_pow, map_sub, map_add, map_one, map_C, map_X, map_ofNat, hcast]
  change 2 * (1 - X * F) ^ 2 = 1 - 2 * C (params.p : ℂ) * X + S'
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((params.p : ℂ) ^ 2 - 4 * params.q) zero_lt_two
  let α : ℂ := ((params.p : ℂ) + d) / 2
  let β : ℂ := ((params.p : ℂ) - d) / 2
  have hsum : α + β = (params.p : ℂ) := by
    dsimp [α, β]
    ring
  have hprod : α * β = (params.q : ℂ) := by
    dsimp [α, β]
    linear_combination -(1 / 4 : ℂ) * hd
  have hV (n : ℕ) : (MetaMathlibExt.lucasV params n : ℂ) = α ^ n + β ^ n := by
    obtain ⟨hdistinct, hdouble⟩ :=
      MetaMathlibExt.lucas_binet_formulas_of_field params α β hsum hprod
    by_cases h : α = β
    · simpa only [← h, two_mul] using (hdouble h.symm n).2
    · exact (hdistinct h n).2
  have hF : F = C α * scaledCatalan α + C β * scaledCatalan β := by
    apply PowerSeries.ext
    intro n
    simp only [F, coeff_map, coeff_mk, map_mul, map_natCast, map_intCast, map_add, coeff_C_mul,
      scaledCatalan, coeff_rescale, catalanSeries_coeff, hV, pow_succ]
    change _ = α * (α ^ n * (catalan n : ℂ)) + β * (β ^ n * (catalan n : ℂ))
    ring
  have hCsum : C α + C β = C (params.p : ℂ) := by rw [← map_add, hsum]
  have hCprod : C α * C β = C (params.q : ℂ) := by rw [← map_mul, hprod]
  -- The two factors give the normalized square root in the hypothesis.
  have hsq : (catalanRoot α * catalanRoot β) ^ 2 = S' ^ 2 := by
    rw [mul_pow, catalanRoot_sq, catalanRoot_sq, hS', ← hCsum, ← hCprod]
    ring
  have hroot : catalanRoot α * catalanRoot β = S' := by
    rcases mul_self_eq_mul_self_iff.mp (by simpa only [pow_two] using hsq) with h | h
    · exact h
    · have hc := congrArg (constantCoeff (R := ℂ)) h
      norm_num [catalanRoot_constantCoeff, hS'0] at hc
  have hsumRoots : catalanRoot α + catalanRoot β = 2 * (1 - X * F) := by
    rw [hF]
    unfold catalanRoot
    ring
  have htwo : (2 : PowerSeries ℂ) ≠ 0 := by
    intro h
    exact (two_ne_zero : (2 : ℂ) ≠ 0) (by
      simpa only [map_ofNat, map_zero] using congrArg (constantCoeff (R := ℂ)) h)
  apply mul_left_cancel₀ htwo
  calc
    _ = (catalanRoot α + catalanRoot β) ^ 2 := by rw [hsumRoots]; ring
    _ = 2 * (1 - 2 * C (params.p : ℂ) * X + S') := by
      rw [add_sq, catalanRoot_sq, catalanRoot_sq, ← hroot, ← hCsum]
      ring

end MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted
