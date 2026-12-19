/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Mean occupancy as a logarithmic derivative of the binding polynomial

For an Adair binding polynomial `P(x) = ∑ βᵢ xⁱ` with fixed coefficients, the mean number of
bound ligands is `x P'(x) / P(x) = d ln P / d ln x` (`meanOccupancy_eq_logDeriv`).

Source: D. Sigg, "A linkage analysis toolkit for studying allosteric networks in ion channels",
Journal of General Physiology 141(1) (2013), 29–60, https://doi.org/10.1085/jgp.201210859,
section "Thermodynamics", Eqs. (4), (7)–(8).
-/

@[expose] public section

namespace MathlibExt.Biology.Biochemistry.BindingPolynomial

open Finset Real

/-- **Mean occupancy as a logarithmic derivative of the binding polynomial.** Let
`P(x) = ∑ᵢ βᵢ xⁱ` (`i = 0, …, N`) be an Adair binding polynomial with fixed coefficients
`βᵢ ≥ 0` and `β₀ = 1`, let `pᵢ(x) = βᵢ xⁱ / P(x)` be the species fractions, and let
`⟨i⟩(x) = ∑ᵢ i pᵢ(x)` be the mean occupancy. Then `P` is smooth and positive on `[0, ∞)`, and for
every `x > 0`:
`⟨i⟩(x) = x P'(x) / P(x) = d ln P(x) / d ln x` (the derivative at `ln x` of `u ↦ ln P(eᵘ)`),
and the fractional saturation is `Y(x) = ⟨i⟩(x) / N = (x / N) d ln P(x) / dx`. Moreover
`⟨i⟩(0) = 0`, which is the value of `x P'(x) / P(x)` at `x = 0`.

Source: D. Sigg, "A linkage analysis toolkit for studying allosteric networks in ion channels",
Journal of General Physiology 141(1) (2013), 29–60, https://doi.org/10.1085/jgp.201210859,
section "Thermodynamics", Eqs. (4), (7)–(8). -/
public theorem meanOccupancy_eq_logDeriv (N : ℕ) (β : Fin (N + 1) → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hβ0 : β 0 = 1) :
    let P : ℝ → ℝ := fun x => ∑ i, β i * x ^ i.val
    let occ : ℝ → ℝ := fun x => ∑ i, (i.val : ℝ) * (β i * x ^ i.val / P x)
    ContDiff ℝ ⊤ P ∧ (∀ x, 0 ≤ x → 0 < P x) ∧
    (∀ x, 0 < x →
      occ x = x * deriv P x / P x ∧
      occ x = deriv (fun u => log (P (exp u))) (log x) ∧
      occ x / N = x / N * deriv (fun y => log (P y)) x) ∧
    occ 0 = 0 ∧ 0 * deriv P 0 / P 0 = occ 0 := by
  intro P occ
  -- `P ≥ 1` on `[0, ∞)`.
  have hP1 : ∀ x, 0 ≤ x → 1 ≤ P x := by
    intro x hx
    have hsplit : P x = β 0 * x ^ (0 : Fin (N + 1)).val +
        ∑ i ∈ univ.erase 0, β i * x ^ i.val := by
      simp only [P]
      rw [Finset.add_sum_erase _ (fun i => β i * x ^ i.val) (Finset.mem_univ 0)]
    have hrest : 0 ≤ ∑ i ∈ univ.erase (0 : Fin (N + 1)), β i * x ^ i.val :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hβ i) (pow_nonneg hx _)
    rw [hsplit, hβ0]
    simp only [Fin.val_zero, pow_zero, mul_one]
    linarith
  have hPpos : ∀ x, 0 ≤ x → 0 < P x := fun x hx => lt_of_lt_of_le one_pos (hP1 x hx)
  -- Termwise derivative.
  have hderiv : ∀ x, HasDerivAt P (∑ i, β i * ((i.val : ℝ) * x ^ (i.val - 1))) x := by
    intro x
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pow i.val x).const_mul (β i)
  have hxP' : ∀ x, x * ∑ i, β i * ((i.val : ℝ) * x ^ (i.val - 1)) =
      ∑ i, (i.val : ℝ) * (β i * x ^ i.val) := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.eq_zero_or_pos i.val with h | h
    · simp [h]
    · have : x * x ^ (i.val - 1) = x ^ i.val := by
        rw [← pow_succ']
        congr 1
        omega
      calc x * (β i * ((i.val : ℝ) * x ^ (i.val - 1)))
          = (i.val : ℝ) * (β i * (x * x ^ (i.val - 1))) := by ring
        _ = (i.val : ℝ) * (β i * x ^ i.val) := by rw [this]
  have hocc : ∀ x, 0 ≤ x → occ x = x * deriv P x / P x := by
    intro x hx
    rw [(hderiv x).deriv, hxP' x]
    simp only [occ]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨?_, hPpos, fun x hx => ⟨hocc x hx.le, ?_, ?_⟩, ?_, ?_⟩
  · simp only [P]
    fun_prop
  · have hPx := hPpos x hx.le
    have hcomp : HasDerivAt (fun u => P (exp u))
        ((∑ i, β i * ((i.val : ℝ) * exp (log x) ^ (i.val - 1))) * exp (log x)) (log x) :=
      (hderiv (exp (log x))).comp (log x) (hasDerivAt_exp (log x))
    have hlog := (hcomp.log (by rw [exp_log hx]; exact hPx.ne')).deriv
    rw [hlog, exp_log hx, hocc x hx.le, (hderiv x).deriv]
    ring
  · have hPx := hPpos x hx.le
    rw [((hderiv x).log hPx.ne').deriv, hocc x hx.le, (hderiv x).deriv]
    ring
  · rw [hocc 0 le_rfl, zero_mul, zero_div]
  · rw [hocc 0 le_rfl]

end MathlibExt.Biology.Biochemistry.BindingPolynomial
