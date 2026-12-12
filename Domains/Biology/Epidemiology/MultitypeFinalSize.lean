/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The multitype final-size map

Barril, Bliman and Cuadrado consider a closed epidemic in which susceptibles belong to finitely
many classes `x ∈ X`, with initial fractions `s₀(x) ≥ 0` summing to `1`, and infected individuals
to finitely many classes `y ∈ Y`. `R₀(x, y) ≥ 0` is the expected number of type-`x` susceptibles
infected by one type-`y` case in a fully susceptible population, and `p(x, y)` is the probability
that an infected type-`x` susceptible becomes a type-`y` case. The final fractions `π(y)` of
type-`y` cases solve the fixed-point equation `π = F(π)` of the map

  `F_k(w) = ∑_j (1 - exp(-∑_i R₀(x_j, y_i) / s₀(x_j) · w_i)) s₀(x_j) p(x_j, y_k)`

(`finalSizeMap`, equation (14) of the source). Its Jacobian at the origin is the next-generation
matrix `G_{k,i} = ∑_j R₀(x_j, y_i) p(x_j, y_k)` (`nextGenerationMatrix`, equation (A1)), whose
spectral radius is the basic reproduction number. The values of `F` on the positive cone are
bounded by `v⁰_k = ∑_j s₀(x_j) p(x_j, y_k)` (`finalSizeBound`), the starting point of the
iteration in the source's proof.

Lean's convention `a / 0 = 0` makes a class with `s₀(x_j) = 0` contribute nothing to `F`. The
source notes that then `R₀(x_j, y) = 0`, which the results below assume where they need it.

The convergence of the fixed-point iteration `F^l(w)` is stated in
`WantedExt.Biology.Epidemiology.MultitypeFinalSizeIterationWanted`.

## Main definitions

* `finalSizeMap s₀ R p`: the map `F` of equation (14).
* `nextGenerationMatrix R p`: the matrix `G` of equation (A1).
* `finalSizeBound s₀ p`: the vector `v⁰` with `v⁰_k = ∑_j s₀(x_j) p(x_j, y_k)`.

## Main results

* `finalSizeMap_zero`: `F(0) = 0`.
* `monotone_finalSizeMap`: `F` is componentwise increasing.
* `finalSizeMap_nonneg`, `finalSizeMap_le_finalSizeBound`: `F(w) ≥ 0` for `w ≥ 0`, and
  `F(w) ≤ v⁰` for every `w`; `sum_finalSizeBound`: `∑_k v⁰_k = 1`.
* `finalSizeMap_le_mulVec`: `F(w) ≤ G w` for every `w`, when `R₀(x_j, ·) = 0` wherever
  `s₀(x_j) = 0`.

## References

* C. Barril, P.-A. Bliman and S. Cuadrado, "Final size for epidemic models with asymptomatic
  transmission", Bull. Math. Biol. 85 (2023) 52, https://doi.org/10.1007/s11538-023-01159-y,
  Section 2.3 (equations (11)–(14)) and Appendix A (equation (A1), Propositions 5 and 7).
-/

@[expose] public section

open Real

namespace Domains.Biology.Epidemiology.MultitypeFinalSize

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Multitype final-size map** (equation (14) of Barril, Bliman and Cuadrado). For initial
susceptible fractions `s₀ : X → ℝ`, reproduction numbers `R : X → Y → ℝ` (`R j i` is the
expected number of type-`x_j` susceptibles infected by one type-`y_i` case in a fully susceptible
population) and transition probabilities `p : X → Y → ℝ` (`p j k` is the probability that an
infected type-`x_j` susceptible becomes a type-`y_k` case), the map `F : ℝ^Y → ℝ^Y` with
`F_k(w) = ∑_j (1 - exp(-∑_i R j i / s₀ j · w_i)) · s₀ j · p j k`. With `a / 0 = 0`, a class with
`s₀ j = 0` contributes `0`.

Source: C. Barril, P.-A. Bliman and S. Cuadrado, "Final size for epidemic models with
asymptomatic transmission", Bull. Math. Biol. 85 (2023) 52, Section 2.3, equation (14). -/
noncomputable def finalSizeMap (s₀ : X → ℝ) (R p : X → Y → ℝ) (w : Y → ℝ) : Y → ℝ :=
  fun k => ∑ j, (1 - exp (-∑ i, R j i / s₀ j * w i)) * s₀ j * p j k

/-- **Next-generation matrix of the multitype epidemic** (equation (A1) of Barril, Bliman and
Cuadrado). The matrix `G` indexed by infected classes with `G k i = ∑_j R j i · p j k`: the
expected number of type-`y_k` cases that one type-`y_i` case produces in a fully susceptible
population.

Source: C. Barril, P.-A. Bliman and S. Cuadrado, "Final size for epidemic models with
asymptomatic transmission", Bull. Math. Biol. 85 (2023) 52, Appendix A, equation (A1). -/
def nextGenerationMatrix (R p : X → Y → ℝ) : Matrix Y Y ℝ :=
  fun k i => ∑ j, R j i * p j k

/-- **Upper bound of the final-size map.** The vector `v⁰` with `v⁰_k = ∑_j s₀ j · p j k`: the
fraction of the population that would become type-`y_k` cases if every susceptible were
infected, and the starting point `v⁰` of the iteration in Proposition 7 of Barril, Bliman and
Cuadrado.

Source: C. Barril, P.-A. Bliman and S. Cuadrado, "Final size for epidemic models with
asymptomatic transmission", Bull. Math. Biol. 85 (2023) 52, Theorem 1 and Appendix A,
Proposition 7. -/
def finalSizeBound (s₀ : X → ℝ) (p : X → Y → ℝ) : Y → ℝ :=
  fun k => ∑ j, s₀ j * p j k

variable {s₀ : X → ℝ} {R p : X → Y → ℝ}

/-- **The origin is a fixed point of the final-size map.** `F(0) = 0`. -/
@[simp]
theorem finalSizeMap_zero (s₀ : X → ℝ) (R p : X → Y → ℝ) : finalSizeMap s₀ R p 0 = 0 := by
  funext k
  simp [finalSizeMap]

/-- **The final-size map is componentwise increasing** (Proposition 5 of Barril, Bliman and
Cuadrado). If `s₀`, `R` and `p` are nonnegative, then `w ≤ w'` implies `F(w) ≤ F(w')`.

Source: C. Barril, P.-A. Bliman and S. Cuadrado, "Final size for epidemic models with
asymptomatic transmission", Bull. Math. Biol. 85 (2023) 52, Appendix A, Proposition 5. -/
theorem monotone_finalSizeMap (hs₀ : ∀ j, 0 ≤ s₀ j) (hR : ∀ j i, 0 ≤ R j i)
    (hp : ∀ j k, 0 ≤ p j k) : Monotone (finalSizeMap s₀ R p) := by
  intro w w' hw k
  refine Finset.sum_le_sum fun j _ => ?_
  have hsum : ∑ i, R j i / s₀ j * w i ≤ ∑ i, R j i / s₀ j * w' i :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hw i) (div_nonneg (hR j i) (hs₀ j))
  have hexp : 1 - exp (-∑ i, R j i / s₀ j * w i) ≤ 1 - exp (-∑ i, R j i / s₀ j * w' i) := by
    have := exp_le_exp.2 (neg_le_neg hsum)
    linarith
  have hsp : 0 ≤ s₀ j * p j k := mul_nonneg (hs₀ j) (hp j k)
  calc (1 - exp (-∑ i, R j i / s₀ j * w i)) * s₀ j * p j k
      = (1 - exp (-∑ i, R j i / s₀ j * w i)) * (s₀ j * p j k) := by ring
    _ ≤ (1 - exp (-∑ i, R j i / s₀ j * w' i)) * (s₀ j * p j k) :=
        mul_le_mul_of_nonneg_right hexp hsp
    _ = (1 - exp (-∑ i, R j i / s₀ j * w' i)) * s₀ j * p j k := by ring

/-- **The final-size map is nonnegative on the positive cone.** If `s₀`, `R` and `p` are
nonnegative and `w ≥ 0`, then `F(w) ≥ 0`. -/
theorem finalSizeMap_nonneg (hs₀ : ∀ j, 0 ≤ s₀ j) (hR : ∀ j i, 0 ≤ R j i)
    (hp : ∀ j k, 0 ≤ p j k) {w : Y → ℝ} (hw : 0 ≤ w) : 0 ≤ finalSizeMap s₀ R p w := by
  have := monotone_finalSizeMap hs₀ hR hp hw
  rwa [finalSizeMap_zero] at this

/-- **The final-size map is bounded by `v⁰`.** If `s₀` and `p` are nonnegative, then
`F(w) ≤ v⁰` for every `w`, where `v⁰_k = ∑_j s₀ j · p j k`. -/
theorem finalSizeMap_le_finalSizeBound (hs₀ : ∀ j, 0 ≤ s₀ j) (hp : ∀ j k, 0 ≤ p j k)
    (w : Y → ℝ) : finalSizeMap s₀ R p w ≤ finalSizeBound s₀ p := by
  intro k
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : 1 - exp (-∑ i, R j i / s₀ j * w i) ≤ 1 := by
    have := exp_pos (-∑ i, R j i / s₀ j * w i)
    linarith
  calc (1 - exp (-∑ i, R j i / s₀ j * w i)) * s₀ j * p j k
      = (1 - exp (-∑ i, R j i / s₀ j * w i)) * (s₀ j * p j k) := by ring
    _ ≤ 1 * (s₀ j * p j k) := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hs₀ j) (hp j k))
    _ = s₀ j * p j k := one_mul _

/-- **The bound `v⁰` sums to `1`.** If the transition probabilities from each susceptible class
sum to `1` and the initial susceptible fractions sum to `1`, then `∑_k v⁰_k = 1`. -/
theorem sum_finalSizeBound (hs₀ : ∑ j, s₀ j = 1) (hp : ∀ j, ∑ k, p j k = 1) :
    ∑ k, finalSizeBound s₀ p k = 1 := by
  simp only [finalSizeBound]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hp, hs₀]

/-- **The final-size map lies below its linearization.** If `s₀` and `p` are nonnegative and
`R j i = 0` whenever `s₀ j = 0`, then `F(w) ≤ G w` for every `w`, where `G` is the
next-generation matrix (from `1 - e^{-t} ≤ t`). -/
theorem finalSizeMap_le_mulVec (hs₀ : ∀ j, 0 ≤ s₀ j) (hRs : ∀ j i, s₀ j = 0 → R j i = 0)
    (hp : ∀ j k, 0 ≤ p j k) (w : Y → ℝ) :
    finalSizeMap s₀ R p w ≤ (nextGenerationMatrix R p).mulVec w := by
  intro k
  have hrhs : (nextGenerationMatrix R p).mulVec w k = ∑ j, ∑ i, R j i * p j k * w i := by
    simp only [Matrix.mulVec, dotProduct, nextGenerationMatrix, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsp : 0 ≤ s₀ j * p j k := mul_nonneg (hs₀ j) (hp j k)
  have hexp : 1 - exp (-∑ i, R j i / s₀ j * w i) ≤ ∑ i, R j i / s₀ j * w i := by
    have := add_one_le_exp (-∑ i, R j i / s₀ j * w i)
    linarith
  have hlin : (∑ i, R j i / s₀ j * w i) * (s₀ j * p j k) = ∑ i, R j i * p j k * w i := by
    rcases eq_or_ne (s₀ j) 0 with h0 | h0
    · simp [h0, hRs j _ h0]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
  calc (1 - exp (-∑ i, R j i / s₀ j * w i)) * s₀ j * p j k
      = (1 - exp (-∑ i, R j i / s₀ j * w i)) * (s₀ j * p j k) := by ring
    _ ≤ (∑ i, R j i / s₀ j * w i) * (s₀ j * p j k) := mul_le_mul_of_nonneg_right hexp hsp
    _ = ∑ i, R j i * p j k * w i := hlin

end Domains.Biology.Epidemiology.MultitypeFinalSize
