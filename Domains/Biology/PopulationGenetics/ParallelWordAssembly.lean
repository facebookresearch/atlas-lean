/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Assembling a genomic word by parallel selection

A target word has `L` letters from an alphabet of `K` letters. In every round, each position
that is still incorrect is re-guessed independently and uniformly at random, and a position that
has been guessed correctly is kept forever; this is selection retaining each beneficial
mutation. The number of rounds until every letter is correct is `T_L`.

## Model

* `letterLaw K`: the uniform law of one guessed letter.
* `guessLaw K L`: the law of an array `g : Fin L × ℕ → Fin K` of independent uniform guesses,
  `g (i, n)` being the letter that position `i` would show in round `n + 1` if it were still
  incorrect then. Once a position is correct its later guesses are ignored, so the position
  is correct after `r` rounds exactly when `g (i, n) = w i` for some `n < r`.
* `rounds w g`: the number of rounds `T_L` until every position is correct, for the target
  word `w`. It is a least element of a set of numbers, so it is `0` on the guess arrays for
  which some position is never correct; for `K ≥ 2` these form a null event.
* `expectedRounds K L w`: the expected number of rounds `E[T_L]`.
* `blindRounds w g` and `blindExpectedRounds K L w`: the "in series" model, in which the whole
  word is re-guessed in every round and only a round that gets every letter right ends the
  search. Its guess array has the same law `guessLaw K L`: round `n + 1` guesses `g (i, n)` for
  every position `i`.

## The asymptotic expansion

With `X = K / (K - 1)` (`growthBase K`), the expected number of rounds has the expansion
`E[T_L] = log L / log X + β(L) + O(1 / L)` as `L → ∞`, with the periodic function

  `β(L) = 1/2 + γ / log X + (2 / log X) Σ_{k ≥ 1} Re (Γ(-1 - χ_k) exp(2πik log_X L) (1 + χ_k))`,
  `χ_k = 2πik / log X`,

where `γ` is Euler's constant (`beta`, `oscillation`, `oscillationTerm`). Since
`Γ(-1 - χ) (1 + χ) = -Γ(-χ)`, this is the classical Fourier series of the mean of a maximum of
independent geometric variables (`oscillationTerm_eq_neg_gamma`). `β` depends on `L` only through
`log_X L` and has period `1` in it (`oscillation_add_one`, `beta_mul_growthBase`). The wanted
statements about `E[T_L]`, the size of the oscillation and the blind-search mean are in
`WantedExt.Biology.PopulationGenetics.ParallelWordAssemblyWanted`.

**The coefficient differs from the source's eq. (7).** Wilf and Ewens print the last factor of
each term as `χ_k`. Their eq. (4), de Bruijn's asymptotics of Knuth's sum `U_{m,n}`, has the term
`n f₋₁(n)`, which contributes `(L + 1) f₋₁(L + 1) - L f₋₁(L) = f₋₁(L + 1) + L (f₋₁(L + 1) -
f₋₁(L))` to `α(L) = 1 + U_{X,L+1} - U_{X,L}`. Their eqs. (5) and (6) keep the second summand and
drop the first, `f₋₁(L + 1) = f₋₁(L) + O(1 / L)`; that is the term `1` in the factor `1 + χ_k`.
With the printed factor `χ_k`, the remainder `E[T_L] - (log L / log X + β(L))` keeps a periodic
part of size about `1.7 × 10⁻⁷` for `K = 2`, so the stated `O(1 / L)` fails; with `1 + χ_k` the
remainder is about `0.72 / L` for `K = 2`.

## Main results

* `isProbabilityMeasure_guessLaw`: for `K ≠ 0`, `guessLaw K L` is a probability measure, so the
  model is not vacuous.
* `rounds_zero`, `rounds_eq_of_isLeast`, `rounds_le_blindRounds`: the stopping times on concrete
  guess arrays, and that parallel selection is never slower than blind search.
* `oscillationTerm_eq_neg_gamma`, `oscillation_add_one`, `beta_mul_growthBase`: the form and the
  periodicity of `β` in `log_X L`.
* `tendsto_mul_log_growthBase`: `K log (K / (K - 1)) → 1` as `K → ∞`, so for a large alphabet
  `log L / log X` is asymptotically `K log L`.

## References

* H. S. Wilf and W. J. Ewens, *There's plenty of time for evolution*, Proc. Natl. Acad. Sci.
  USA 107 (2010), no. 52, 22454–22456, <https://doi.org/10.1073/pnas.1016207107>
  (arXiv:1010.5178): the model, Theorem 1 and eqs. (2)–(7). The source writes `β(L)` for the
  periodic function and `log` for the natural logarithm. The coefficient `1 + χ_k` is derived here
  from the source's eq. (4).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal Real

namespace Domains.Biology.PopulationGenetics.ParallelWordAssembly

/-! ### The guessing model -/

/-- **The law of one guessed letter**: the uniform measure on the `K`-letter alphabet `Fin K`,
which is a probability measure exactly when `K ≠ 0`. -/
noncomputable def letterLaw (K : ℕ) : Measure (Fin K) :=
  ProbabilityTheory.uniformOn Set.univ

/-- **The law of all guesses**: independent uniform letters `g (i, n)`, one for every position
`i : Fin L` and every round `n : ℕ` (the guess shown in round `n + 1` if the position is still
incorrect then). -/
noncomputable def guessLaw (K L : ℕ) : Measure (Fin L × ℕ → Fin K) :=
  Measure.infinitePi fun _ : Fin L × ℕ => letterLaw K

/-- **The number of rounds `T_L` to assemble the word `w` in parallel.** A position is correct
after `r` rounds exactly when one of its first `r` guesses is the letter of `w` there, because a
correct position is kept; `T_L` is the least `r` for which every position is correct. It is `0`
for a guess array on which some position is never correct (the least element of an empty set). -/
noncomputable def rounds {K L : ℕ} (w : Fin L → Fin K) (g : Fin L × ℕ → Fin K) : ℕ :=
  sInf {r : ℕ | ∀ i : Fin L, ∃ n < r, g (i, n) = w i}

/-- **The expected number of rounds `E[T_L]`** to assemble the word `w` (the Bochner integral of
`rounds w` against `guessLaw K L`, which is `0` if `rounds w` is not integrable). -/
noncomputable def expectedRounds (K L : ℕ) (w : Fin L → Fin K) : ℝ :=
  ∫ g, (rounds w g : ℝ) ∂guessLaw K L

/-- **The number of rounds of blind search**: the whole word is re-guessed in every round, so the
search stops at the first round `n + 1` in which every position shows its letter of `w`. It is `0`
for a guess array on which no round guesses the whole word (the least element of an empty set). -/
noncomputable def blindRounds {K L : ℕ} (w : Fin L → Fin K) (g : Fin L × ℕ → Fin K) : ℕ :=
  sInf {r : ℕ | ∃ n < r, ∀ i : Fin L, g (i, n) = w i}

/-- **The expected number of rounds of blind search** for the word `w` (the Bochner integral of
`blindRounds w` against `guessLaw K L`, which is `0` if `blindRounds w` is not integrable). -/
noncomputable def blindExpectedRounds (K L : ℕ) (w : Fin L → Fin K) : ℝ :=
  ∫ g, (blindRounds w g : ℝ) ∂guessLaw K L

section Model

variable {K L : ℕ}

/-- For `K ≠ 0` the uniform law of a letter is a probability measure. -/
theorem isProbabilityMeasure_letterLaw (hK : K ≠ 0) : IsProbabilityMeasure (letterLaw K) := by
  have : NeZero K := ⟨hK⟩
  unfold letterLaw
  infer_instance

/-- For `K ≠ 0` the law of all guesses is a probability measure: the model is not vacuous. -/
theorem isProbabilityMeasure_guessLaw (hK : K ≠ 0) : IsProbabilityMeasure (guessLaw K L) := by
  have := isProbabilityMeasure_letterLaw hK
  unfold guessLaw
  infer_instance

/-- With no letters to guess, the word is assembled in no rounds. -/
theorem rounds_zero (w : Fin 0 → Fin K) (g : Fin 0 × ℕ → Fin K) : rounds w g = 0 := by
  simp [rounds]

/-- **The stopping time on a concrete guess array.** If, among the first `r` guesses, every
position `i` has a guess `g (i, n) = w i`, and for every `r' < r` some position has no correct
guess among its first `r'`, then the word is complete after exactly `r` rounds:
`rounds w g = r`. -/
theorem rounds_eq_of_isLeast {w : Fin L → Fin K} {g : Fin L × ℕ → Fin K} {r : ℕ}
    (hr : ∀ i : Fin L, ∃ n < r, g (i, n) = w i)
    (hmin : ∀ r' < r, ∃ i : Fin L, ∀ n < r', g (i, n) ≠ w i) : rounds w g = r := by
  apply le_antisymm
  · exact Nat.sInf_le hr
  · by_contra h
    push Not at h
    have hne : {r : ℕ | ∀ i : Fin L, ∃ n < r, g (i, n) = w i}.Nonempty := ⟨r, hr⟩
    obtain ⟨i, hi⟩ := hmin _ h
    obtain ⟨n, hn, hgn⟩ := Nat.sInf_mem hne i
    exact hi n hn hgn

/-- **Parallel selection is never slower than blind search.** If some round guesses the whole
word, then `rounds w g ≤ blindRounds w g`: the first such round `n + 1` completes the word in
parallel too, because every position is correct after it. -/
theorem rounds_le_blindRounds {w : Fin L → Fin K} {g : Fin L × ℕ → Fin K}
    (h : ∃ n, ∀ i : Fin L, g (i, n) = w i) : rounds w g ≤ blindRounds w g := by
  have hne : {r : ℕ | ∃ n < r, ∀ i : Fin L, g (i, n) = w i}.Nonempty := by
    obtain ⟨n, hn⟩ := h
    exact ⟨n + 1, n, Nat.lt_succ_self n, hn⟩
  obtain ⟨n, hn, hall⟩ := Nat.sInf_mem hne
  exact Nat.sInf_le fun i => ⟨n, hn, hall i⟩

end Model

/-! ### The periodic term of the expansion -/

/-- **The ratio `X = K / (K - 1)`** whose logarithm is the rate of the expansion
`E[T_L] = log L / log X + β(L) + O(1 / L)`. -/
noncomputable def growthBase (K : ℕ) : ℝ := (K : ℝ) / ((K : ℝ) - 1)

/-- **The `k`-th term of the oscillating part of `β`** (index `k + 1` in the sum over `k ≥ 1`), as
a function of `u = log_X L`:
`Re (Γ(-1 - 2πi(k+1) / log X) exp(2πi(k+1) u) (1 + 2πi(k+1) / log X))`.
This is eq. (7) of Wilf and Ewens with its last factor `2πik / log X` replaced by
`1 + 2πik / log X` (see the module documentation). -/
noncomputable def oscillationTerm (X u : ℝ) (k : ℕ) : ℝ :=
  (Complex.Gamma (-1 - 2 * π * Complex.I * ((k : ℂ) + 1) / Real.log X) *
    Complex.exp (2 * π * Complex.I * ((k : ℂ) + 1) * u) *
    (1 + 2 * π * Complex.I * ((k : ℂ) + 1) / Real.log X)).re

/-- **The oscillating part of `β`** as a function of `u = log_X L`:
`(2 / log X) Σ_{k ≥ 1} Re (Γ(-1 - χ_k) exp(2πik u) (1 + χ_k))` with `χ_k = 2πik / log X`. It is a
`tsum`, so it is `0` if the series is not summable; the series converges, and the wanted statement
`WantedExt.Biology.PopulationGenetics.ParallelWordAssemblyWanted.expectedRounds_asymptotics`
asserts it. -/
noncomputable def oscillation (X u : ℝ) : ℝ :=
  2 / Real.log X * ∑' k : ℕ, oscillationTerm X u k

/-- **The periodic function `β(L)`** (the corrected eq. (7) of Wilf and Ewens):
`1/2 + γ / log X + oscillation X (log_X L)`, where `γ` is Euler's constant. -/
noncomputable def beta (X L : ℝ) : ℝ :=
  1 / 2 + Real.eulerMascheroniConstant / Real.log X + oscillation X (Real.logb X L)

/-- **The classical form of the term**: for `X ≠ 1`, `X > 0`,
`Γ(-1 - χ) (1 + χ) = -Γ(-χ)`, so
`oscillationTerm X u k = -Re (Γ(-χ_k) exp(2πi(k+1) u))`, with `χ_k = 2πi(k+1) / log X`. -/
theorem oscillationTerm_eq_neg_gamma {X : ℝ} (hX : Real.log X ≠ 0) (u : ℝ) (k : ℕ) :
    oscillationTerm X u k =
      -(Complex.Gamma (-(2 * π * Complex.I * ((k : ℂ) + 1) / Real.log X)) *
        Complex.exp (2 * π * Complex.I * ((k : ℂ) + 1) * u)).re := by
  unfold oscillationTerm
  set χ : ℂ := 2 * π * Complex.I * ((k : ℂ) + 1) / Real.log X with hχ
  have him : χ.im = 2 * π * ((k : ℝ) + 1) / Real.log X := by
    rw [hχ, Complex.div_ofReal_im]
    simp
  have hne : (-1 - χ) ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.neg_im, Complex.one_im, Complex.zero_im] at h2
    rw [him] at h2
    have : 2 * π * ((k : ℝ) + 1) / Real.log X ≠ 0 := by positivity
    simp_all
  have hg : Complex.Gamma (-1 - χ + 1) = (-1 - χ) * Complex.Gamma (-1 - χ) :=
    Complex.Gamma_add_one _ hne
  have h2 : (-1 - χ + 1) = -χ := by ring
  rw [h2] at hg
  have key : Complex.Gamma (-1 - χ) * (1 + χ) = -Complex.Gamma (-χ) := by
    rw [hg]
    ring
  have : Complex.Gamma (-1 - χ) * Complex.exp (2 * π * Complex.I * ((k : ℂ) + 1) * u) * (1 + χ) =
      -(Complex.Gamma (-χ) * Complex.exp (2 * π * Complex.I * ((k : ℂ) + 1) * u)) := by
    calc _ = (Complex.Gamma (-1 - χ) * (1 + χ)) *
          Complex.exp (2 * π * Complex.I * ((k : ℂ) + 1) * u) := by ring
      _ = _ := by rw [key]; ring
  rw [this, Complex.neg_re]

theorem oscillationTerm_add_one (X u : ℝ) (k : ℕ) :
    oscillationTerm X (u + 1) k = oscillationTerm X u k := by
  unfold oscillationTerm
  have h : Complex.exp (2 * π * Complex.I * ((k : ℂ) + 1) * ((u + 1 : ℝ) : ℂ)) =
      Complex.exp (2 * π * Complex.I * ((k : ℂ) + 1) * (u : ℂ)) := by
    have : 2 * π * Complex.I * ((k : ℂ) + 1) * ((u + 1 : ℝ) : ℂ) =
        2 * π * Complex.I * ((k : ℂ) + 1) * (u : ℂ) + ((k + 1 : ℕ) : ℂ) * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [h]

/-- **`β` has period `1` in `log_X L`**: the oscillating part is `1`-periodic in
`u = log_X L`. -/
theorem oscillation_add_one (X u : ℝ) : oscillation X (u + 1) = oscillation X u := by
  unfold oscillation
  simp only [oscillationTerm_add_one]

/-- **`β` depends on `L` only through `log_X L`**: `β(X L) = β(L)` for `L > 0` and `X > 1`, so
`β` is a periodic function of `log L` with period `log X`. -/
theorem beta_mul_growthBase {X : ℝ} (hX : 1 < X) {L : ℝ} (hL : 0 < L) :
    beta X (X * L) = beta X L := by
  have hX0 : 0 < X := by linarith
  have hlog : Real.logb X (X * L) = Real.logb X L + 1 := by
    rw [Real.logb_mul hX0.ne' hL.ne', Real.logb_self_eq_one hX]
    ring
  unfold beta
  rw [hlog, oscillation_add_one]

/-! ### The large-alphabet approximation -/

/-- **`log (K / (K - 1)) ≈ 1 / K` for a large alphabet**: `K log (K / (K - 1)) → 1` as the number
`K` of letters grows, so for a fixed word length the leading term `log L / log X` of the expansion
is asymptotically `K log L`. -/
theorem tendsto_mul_log_growthBase :
    Tendsto (fun K : ℕ => (K : ℝ) * Real.log (growthBase K)) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => x * Real.log (1 + (-1) / x)) atTop (𝓝 (-1)) :=
    Real.tendsto_mul_log_one_add_div_atTop (-1)
  have h1 := (h.neg).comp tendsto_natCast_atTop_atTop
  refine h1.congr' ?_ |>.trans_eq (by simp)
  filter_upwards [eventually_gt_atTop 1] with K hK
  have hK0 : (0 : ℝ) < K := by positivity
  have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
  have hsub : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  simp only [Function.comp, growthBase]
  have : 1 + (-1) / (K : ℝ) = ((K : ℝ) - 1) / K := by field_simp; ring
  rw [this, Real.log_div hsub.ne' hK0.ne', Real.log_div hK0.ne' hsub.ne']
  ring

end Domains.Biology.PopulationGenetics.ParallelWordAssembly
