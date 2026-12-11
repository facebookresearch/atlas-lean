/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# The inverse-square distribution on nonempty binary words

The length is sampled first, then a uniform word of that length. To realize the inverse-square
length law one can propose a length from a telescoping rational distribution, then accept it
with a length-dependent rational probability. The normalizing constant involving π appears in
the proof but is not an input to the acceptance decision.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
joint draft, Example 15.3, equation (3), p. 271,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The inverse-square word distribution is the source construction; the rejection implementation
and its success probability are derived here.
-/

public section

namespace ComplexityTheory.BaselWords

open Finset Filter Real
open scoped ENNReal

private abbrev Word := (n : ℕ) × Fin (2 ^ (n + 1))

private noncomputable def raw (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2
private noncomputable def atom (w : Word) : ℝ :=
  (6 / π ^ 2) * raw w.1 / (2 : ℝ) ^ (w.1 + 1)

private theorem series : HasSum raw (π ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1
    (g := π ^ 2 / 6)).2 (by simpa using hasSum_zeta_two)
  unfold raw
  simpa using h

private theorem width_sum (n : ℕ) :
    ∑' w : Fin (2 ^ (n + 1)), ENNReal.ofReal (atom ⟨n, w⟩) =
      ENNReal.ofReal ((6 / π ^ 2) * raw n) := by
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by dsimp [atom, raw]; positivity)]
  congr 1; simp [atom]; field_simp

/-- **A normalized inverse-square law on positive-width binary words.**
An outcome $(n,j)$ stands for the word of width $n+1$ with binary value $j$, retaining leading
zeros. Its mass is $6/(\pi^2 (n+1)^2 2^{n+1})$. The masses sum to one; no empty word is used.

Source: Arora and Barak, 8 January 2007 draft, Example 15.3, equation (3), p. 271,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the second displayed word law,
normalized using the sum of the reciprocal squares. -/
noncomputable def wordLaw : PMF ((n : ℕ) × Fin (2 ^ (n + 1))) := by
  refine ⟨fun w ↦ ENNReal.ofReal (atom w), CompleteLattice.summable.hasSum_iff.mpr ?_⟩
  rw [tsum_sigma (fun n j ↦ ENNReal.ofReal (atom ⟨n, j⟩)), tsum_congr width_sum,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by dsimp [raw]; positivity)
      ((series.mul_left (6 / π ^ 2)).summable), (series.mul_left _).tsum_eq]
  have h : 6 / π ^ 2 * (π ^ 2 / 6) = 1 := by field_simp [Real.pi_ne_zero]
  simp [h]

/-- **Mass of an individual inverse-square word.**
Each particular binary word of positive length $n+1$ has probability
$6/(\pi^2(n+1)^2 2^{n+1})$, regardless of its binary value.

Source: Arora and Barak, 8 January 2007 draft, Example 15.3, equation (3), p. 271,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The index $n$ here is one less than the
word length, so the formula never divides by a zero length. -/
theorem word_mass (n : ℕ) (j : Fin (2 ^ (n + 1))) : wordLaw ⟨n, j⟩ =
    ENNReal.ofReal (6 / π ^ 2 / ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ (n + 1)) := by
  change ENNReal.ofReal (atom ⟨n, j⟩) = _
  simp [atom, raw, div_eq_mul_inv]

/-- **The width marginal of the inverse-square word law.**
At positive width $n+1$, summing over every possible word, including words with leading zeros,
gives mass $6/(\pi^2(n+1)^2)$. All words at that width have the same probability.

Source: Arora and Barak, 8 January 2007 draft, Example 15.3, equation (3), p. 271,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes first choosing the
length with this marginal and then choosing a uniform word. -/
theorem width_mass (n : ℕ) : (∑' j : Fin (2 ^ (n + 1)), wordLaw ⟨n, j⟩) =
    ENNReal.ofReal (6 / π ^ 2 / ((n : ℝ) + 1) ^ 2) := by
  change (∑' j : Fin (2 ^ (n + 1)), ENNReal.ofReal (atom ⟨n, j⟩)) = _
  simpa [raw, div_eq_mul_inv] using width_sum n

/-- **Rational acceptance gate for a proposed word length.**
For width $n+1$, a uniform ticket in $0,\ldots,2(n+1)-1$ is accepted when it is below $n+2$.
Thus every width-one proposal is kept. Neither the ticket comparison nor its bounds involve π.

Source: Arora and Barak, 8 January 2007 draft, Example 15.3, equations (1)–(3), pp. 270–271,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The gate is a local construction for
sampling the second displayed law from the first; the source does not specify rejection sampling. -/
@[expose] def keep (n : ℕ) (ticket : Fin (2 * (n + 1))) : Bool := decide (ticket.val < n + 2)

private theorem kept_count (n : ℕ) : (univ.filter (fun t ↦ keep n t)).card = n + 2 := by
  cases n with
  | zero => decide
  | succ n =>
    let b : Fin (2 * (n + 1 + 1)) := ⟨n + 1 + 2, by omega⟩
    have h : univ.filter (fun t ↦ keep (n + 1) t) = Iio b := by ext t; simp [keep, b, Fin.lt_def]
    rw [h, Fin.card_Iio]

private noncomputable def propose (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1) * (n + 2))
private noncomputable def kept (n : ℕ) : ℝ :=
  propose n * (univ.filter (fun t ↦ keep n t)).card / (2 * ((n : ℝ) + 1))

private theorem kept_eq (n : ℕ) : kept n = (1 / 2) * raw n := by
  rw [kept, kept_count]; simp [propose, raw]; field_simp

/-- **One rejection trial accepts with probability π squared over twelve.**
Propose width $n+1$ with mass $1/((n+1)(n+2))$ and use the uniform ticket gate. The proposal
is normalized, and the total accepted mass is $\pi^2/12$. The weight at a particular width is
its proposal mass times the fraction of tickets that pass.

Source: Arora and Barak, 8 January 2007 draft, Example 15.3, equations (1)–(3), pp. 270–271,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The two length laws are from the source;
the acceptance probability and ticket counting argument are local. -/
theorem accepted_mass :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) * (n + 2))) 1 ∧
    HasSum (fun n : ℕ ↦ (1 / (((n : ℝ) + 1) * (n + 2))) *
      (univ.filter (fun t ↦ keep n t)).card / (2 * ((n : ℝ) + 1))) (π ^ 2 / 12) := by
  constructor
  · apply (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity) _).2
    have partials (k : ℕ) : (∑ n ∈ range k, propose n) = 1 - 1 / ((k : ℝ) + 1) := by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ih]; simp [propose]; field_simp; ring
    change Tendsto (fun k ↦ ∑ n ∈ range k, propose n) atTop _
    simp_rw [partials]; simpa using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · change HasSum kept _
    simp_rw [funext kept_eq]
    convert series.mul_left (1 / 2) using 1; ring

/-- **The first accepted proposal has the inverse-square word law.**
For each nonempty word, sum its probability of first being returned after exactly $r$ rejected
independent trials over all $r\ge0$. In one trial its probability is the proposed width mass
times the passing ticket fraction divided by the number of words at that width. This series
sums to the atom of the normalized law, so repeated trials lose no probability to nontermination.

Source: Arora and Barak, 8 January 2007 draft, Example 15.3, equation (3), p. 271,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The target distribution is the source's;
the rational gate and first-acceptance series are the implementation and proof supplied here. -/
theorem first_accepted (n : ℕ) (j : Fin (2 ^ (n + 1))) :
    HasSum (fun r : ℕ ↦ (1 - π ^ 2 / 12) ^ r *
      ((1 / (((n : ℝ) + 1) * (n + 2))) * (univ.filter (fun t ↦ keep n t)).card /
        (2 * ((n : ℝ) + 1)) / (2 : ℝ) ^ (n + 1))) (wordLaw ⟨n, j⟩).toReal := by
  have hlo : 0 < π ^ 2 / 12 := by positivity
  have hbound := mul_self_lt_mul_self Real.pi_pos.le Real.pi_lt_d2
  have hhi : π ^ 2 / 12 < 1 := by nlinarith
  have series' := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hhi.le)
    (sub_lt_self 1 hlo)).mul_right (kept n / (2 : ℝ) ^ (n + 1))
  convert series' using 1
  · rfl
  change (ENNReal.ofReal (atom ⟨n, j⟩)).toReal = _
  rw [ENNReal.toReal_ofReal (by dsimp [atom, raw]; positivity), kept_eq]
  simp [atom]; field_simp; ring

end ComplexityTheory.BaselWords
