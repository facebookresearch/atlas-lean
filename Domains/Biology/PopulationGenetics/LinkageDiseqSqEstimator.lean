/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Linkage
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The haplotype-count estimator of the squared linkage disequilibrium

Two biallelic loci with alleles `A`/`a` and `B`/`b`; a haplotype is a pair `g : Bool × Bool`
(`true` = `A` at the first locus, `true` = `B` at the second), as in `Linkage.linkageDiseq`, so
`AB = (true, true)`, `Ab = (true, false)`, `aB = (false, true)` and `ab = (false, false)`. For
haplotype frequencies `f`, the linkage disequilibrium is `D = f_AB f_ab - f_Ab f_aB`. From a phased
sample of `n ≥ 4` haplotypes with counts `n_AB, n_Ab, n_aB, n_ab`, the haplotype-count estimator
of `D²` is
`(n_AB (n_AB - 1) n_ab (n_ab - 1) + n_Ab (n_Ab - 1) n_aB (n_aB - 1) - 2 n_AB n_Ab n_aB n_ab) /
(n (n - 1) (n - 2) (n - 3))`.
Ragsdale and Gravel write each of its three terms as a product of binomial coefficients of the
counts divided by `C(n, 4)`, with a reciprocal multinomial factor that accounts for the number of
distinct orderings of the sampled haplotypes. Each product of binomial coefficients is the number
of four-element subsets of the sample with a given haplotype composition, and the multinomial
coefficients are `6`, `6` and `24`. The terms correspond to the probabilities `f_AB² f_ab²`,
`f_Ab² f_aB²` and `f_AB f_Ab f_aB f_ab` that four independent ordered draws show the haplotypes
`(AB, AB, ab, ab)`, `(Ab, Ab, aB, aB)` and `(AB, Ab, aB, ab)`, and `D²` is the first plus the
second minus twice the third. The estimator can be negative, so it is not the square of any
estimate of `D`.

## Main definitions

* `linkageDiseqSqEstimator`: the haplotype-count estimator of `D²`.

## Main results

* `linkageDiseqSqEstimator_spec`: for all counts, the multinomial form of the estimator, with
  multinomial coefficients `6`, `6` and `24`; for every sample of `n` haplotypes, the numerators
  `C(n_AB, 2) C(n_ab, 2)`, `C(n_Ab, 2) C(n_aB, 2)` and `n_AB n_Ab n_aB n_ab` count its
  four-element subsets of compositions `(2, 0, 0, 2)`, `(0, 2, 2, 0)` and `(1, 1, 1, 1)`, and each
  multinomial coefficient counts the orderings of its composition; for haplotype frequencies `f`
  that are the point masses of a probability measure on haplotypes, the probabilities that four
  independent draws show `(AB, AB, ab, ab)`, `(Ab, Ab, aB, aB)` and `(AB, Ab, aB, ab)` in order,
  and `D² = P(AB, AB, ab, ab) + P(Ab, Ab, aB, aB) - 2 P(AB, Ab, aB, ab)`; and, for every
  `n ≥ 4`, counts with total `n` at which the estimator is negative, so that at some counts with
  total `n` it differs from the square of any real function of the counts.

## References

* A. P. Ragsdale and S. Gravel, *Unbiased estimation of linkage disequilibrium from unphased
  data*, Mol. Biol. Evol. 37 (2020), 923–932, Materials and Methods, "Estimating Statistics from
  Phased Data", and Discussion, "Tradeoffs and Limitations". https://doi.org/10.1093/molbev/msz265
-/

@[expose] public section

open Finset MeasureTheory
open MathlibExt.Biology.PopulationGenetics.Linkage (linkageDiseq)

namespace Domains.Biology.PopulationGenetics.LinkageDiseqSqEstimator

/-- **Haplotype-count estimator of the squared linkage disequilibrium.** For the haplotype counts
`c : Bool × Bool → ℕ` of a phased sample of `n = ∑ g, c g` haplotypes, with `AB = (true, true)`,
`Ab = (true, false)`, `aB = (false, true)` and `ab = (false, false)` as in `linkageDiseq`,
`D²̂ = (n_AB (n_AB - 1) n_ab (n_ab - 1) + n_Ab (n_Ab - 1) n_aB (n_aB - 1) - 2 n_AB n_Ab n_aB n_ab) /
(n (n - 1) (n - 2) (n - 3))`, computed in `ℝ`. The estimator is meant for `n ≥ 4`; for `n < 4`
the numerator and the denominator are both `0`, and so is the value (`x / 0 = 0`). (Ragsdale and
Gravel, *Mol. Biol. Evol.* 37 (2020), Materials and Methods, "Estimating Statistics from Phased
Data".) -/
noncomputable def linkageDiseqSqEstimator (c : Bool × Bool → ℕ) : ℝ :=
  ((c (true, true) : ℝ) * (c (true, true) - 1) * c (false, false) * (c (false, false) - 1) +
      (c (true, false) : ℝ) * (c (true, false) - 1) * c (false, true) * (c (false, true) - 1) -
      2 * c (true, true) * c (true, false) * c (false, true) * c (false, false)) /
    (((∑ g, c g : ℕ) : ℝ) * (((∑ g, c g : ℕ) : ℝ) - 1) * (((∑ g, c g : ℕ) : ℝ) - 2) *
      (((∑ g, c g : ℕ) : ℝ) - 3))

/-- `24 C(n, 4) = n (n - 1) (n - 2) (n - 3)` in `ℝ`, for every `n`. -/
private theorem cast_choose_four_mul (n : ℕ) :
    (n.choose 4 : ℝ) * 24 = n * (n - 1) * (n - 2) * (n - 3) := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

/-- The four-element subsets of a sample `s` with a given composition `k` (`k g` haplotypes of
each type `g`) are counted by `∏ g, C(#{i | s i = g}, k g)`. -/
private theorem card_powersetCard_composition {n : ℕ} (s : Fin n → Bool × Bool)
    (k : Bool × Bool → ℕ) :
    #{T ∈ (univ : Finset (Fin n)).powersetCard (∑ g, k g) | ∀ g, #{i ∈ T | s i = g} = k g} =
      ∏ g, (#{i | s i = g}).choose (k g) := by
  set P : Finset (Bool × Bool → Finset (Fin n)) :=
    Fintype.piFinset fun g ↦ ({i | s i = g} : Finset (Fin n)).powersetCard (k g) with hP
  have hcard : #P = ∏ g, (#{i | s i = g}).choose (k g) := by
    simp [hP, Fintype.card_piFinset, card_powersetCard]
  have hsub : ∀ F ∈ P, ∀ g, F g ⊆ ({i | s i = g} : Finset (Fin n)) := fun F hF g ↦
    (mem_powersetCard.1 (Fintype.mem_piFinset.1 hF g)).1
  have hfilter : ∀ F ∈ P, ∀ g, {i ∈ univ.biUnion F | s i = g} = F g := by
    intro F hF g
    ext i
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨g', hi⟩, rfl⟩
      have := hsub F hF g' hi
      simp only [mem_filter, mem_univ, true_and] at this
      rwa [this]
    · intro hi
      have := hsub F hF g hi
      simp only [mem_filter, mem_univ, true_and] at this
      exact ⟨⟨g, hi⟩, this⟩
  rw [← hcard]
  refine card_nbij' (fun T g ↦ {i ∈ T | s i = g}) (fun F ↦ univ.biUnion F) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hT
    simp only [hP, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, mem_coe, mem_powersetCard,
      true_implies]
    exact fun g ↦ ⟨fun i hi ↦ by simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.2,
      hT.2 g⟩
  · intro F hF
    simp only [mem_coe] at hF
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq,
      hfilter F hF]
    refine ⟨?_, fun g ↦ (mem_powersetCard.1 (Fintype.mem_piFinset.1 hF g)).2⟩
    rw [card_biUnion]
    · exact sum_congr rfl fun g _ ↦ (mem_powersetCard.1 (Fintype.mem_piFinset.1 hF g)).2
    · intro g _ g' _ hgg'
      refine disjoint_left.2 fun i hi hi' ↦ hgg' ?_
      have h1 := hsub F hF g hi
      have h2 := hsub F hF g' hi'
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      rw [← h1, ← h2]
  · intro T _
    ext i
    simp
  · intro F hF
    funext g
    exact hfilter F hF g

/-- The probability that four independent draws from `μ` show the ordered haplotypes `w` is
`∏ i, μ.real {w i}`. -/
private theorem measureReal_pi_singleton (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ]
    (w : Fin 4 → Bool × Bool) :
    (Measure.pi fun _ : Fin 4 ↦ μ).real {w} = ∏ i, μ.real {w i} := by
  simp [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]

/-- **Multinomial form, subset and ordering counts, ordered-draw probabilities and sign of the
haplotype-count estimator of `D²`.** Write `AB = (true, true)`, `Ab = (true, false)`,
`aB = (false, true)` and `ab = (false, false)`, and let `k₁`, `k₂` and `k₃` be the haplotype
compositions `(2, 0, 0, 2)`, `(0, 2, 2, 0)` and `(1, 1, 1, 1)` in the order `AB, Ab, aB, ab`: two
`AB` and two `ab`, two `Ab` and two `aB`, and one of each. Write `C(4; k)` for the multinomial
coefficient `Nat.multinomial univ k`.

1. For all haplotype counts `c` with `n = ∑ g, c g`,
`D²̂ = C(n_AB, 2) C(n_ab, 2) / (C(4; k₁) C(n, 4)) + C(n_Ab, 2) C(n_aB, 2) / (C(4; k₂) C(n, 4)) -
2 n_AB n_Ab n_aB n_ab / (C(4; k₃) C(n, 4))`; for `n < 4` both sides are `0`.
2. The multinomial coefficients are `C(4; k₁) = 6`, `C(4; k₂) = 6` and `C(4; k₃) = 24`.
3. For every sample `s : Fin n → Bool × Bool` of `n` haplotypes, with counts
`n_g = #{i | s i = g}`, the numbers of four-element subsets of the sample with compositions `k₁`,
`k₂` and `k₃` are `C(n_AB, 2) C(n_ab, 2)`, `C(n_Ab, 2) C(n_aB, 2)` and `n_AB n_Ab n_aB n_ab`.
4. For `k` each of `k₁`, `k₂` and `k₃`, the orderings of the composition `k`, the sequences
`w : Fin 4 → Bool × Bool` in which each haplotype `g` occurs exactly `k g` times, number `C(4; k)`.
5. For haplotype frequencies `f` that are the point masses `μ.real {g}` of a probability measure
`μ` on haplotypes, so that `f` lies on the probability simplex, the probabilities `P(w)` that four
independent draws from `μ` show, in order, the haplotypes `w = (AB, AB, ab, ab)`,
`(Ab, Ab, aB, aB)` and `(AB, Ab, aB, ab)` are `f_AB² f_ab²`, `f_Ab² f_aB²` and
`f_AB f_Ab f_aB f_ab`, and the linkage disequilibrium `D = f_AB f_ab - f_Ab f_aB` (`linkageDiseq f`)
satisfies `D² = P(AB, AB, ab, ab) + P(Ab, Ab, aB, aB) - 2 P(AB, Ab, aB, ab)`.
6. For every `n ≥ 4`, the estimator is negative at some counts with total `n`, such as
`(n_AB, n_Ab, n_aB, n_ab) = (1, 1, 1, n - 3)`; hence for every `n ≥ 4` and every real function `e`
of the counts, such as an estimate of `D`, `D²̂ ≠ e²` at some counts with total `n`: the estimator
is not the square of an estimate of `D`.

(Ragsdale and Gravel, *Mol. Biol. Evol.* 37 (2020): Materials and Methods, "Estimating Statistics
from Phased Data", gives the estimator in the form of item 1, with multinomial factors that
account for the number of distinct orderings, and reads each term of the expansion of `D²` as the
probability of an ordered configuration of four sampled haplotypes, citing Strobeck and Morgan,
*Genetics* 88 (1978), 829–844, and Hudson, *Genetics* 109 (1985), 611–631, for that reading;
Discussion, "Tradeoffs and Limitations", notes that the estimator can take values outside the
expected range of `D²`, which item 6 makes precise.) -/
theorem linkageDiseqSqEstimator_spec :
    let k₁ : Bool × Bool → ℕ := Pi.single (true, true) 2 + Pi.single (false, false) 2
    let k₂ : Bool × Bool → ℕ := Pi.single (true, false) 2 + Pi.single (false, true) 2
    let k₃ : Bool × Bool → ℕ := 1
    (∀ c : Bool × Bool → ℕ, linkageDiseqSqEstimator c =
      ((c (true, true)).choose 2 * (c (false, false)).choose 2 : ℝ) /
          (Nat.multinomial univ k₁ * (∑ g, c g).choose 4) +
        ((c (true, false)).choose 2 * (c (false, true)).choose 2 : ℝ) /
          (Nat.multinomial univ k₂ * (∑ g, c g).choose 4) -
        2 * c (true, true) * c (true, false) * c (false, true) * c (false, false) /
          (Nat.multinomial univ k₃ * (∑ g, c g).choose 4 : ℝ)) ∧
    (Nat.multinomial univ k₁ = 6 ∧ Nat.multinomial univ k₂ = 6 ∧
      Nat.multinomial univ k₃ = 24) ∧
    (∀ (n : ℕ) (s : Fin n → Bool × Bool),
      let c : Bool × Bool → ℕ := fun g ↦ #{i | s i = g}
      let S : (Bool × Bool → ℕ) → ℕ := fun k ↦
        #{T ∈ (univ : Finset (Fin n)).powersetCard 4 | ∀ g, #{i ∈ T | s i = g} = k g}
      S k₁ = (c (true, true)).choose 2 * (c (false, false)).choose 2 ∧
      S k₂ = (c (true, false)).choose 2 * (c (false, true)).choose 2 ∧
      S k₃ = c (true, true) * c (true, false) * c (false, true) * c (false, false)) ∧
    (∀ k ∈ [k₁, k₂, k₃],
      #{w : Fin 4 → Bool × Bool | ∀ g, #{i | w i = g} = k g} = Nat.multinomial univ k) ∧
    (∀ (f : Bool × Bool → ℝ) (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ],
      (∀ g, μ.real {g} = f g) →
      let P : (Fin 4 → Bool × Bool) → ℝ := fun w ↦ (Measure.pi fun _ : Fin 4 ↦ μ).real {w}
      P ![(true, true), (true, true), (false, false), (false, false)] =
          f (true, true) ^ 2 * f (false, false) ^ 2 ∧
        P ![(true, false), (true, false), (false, true), (false, true)] =
          f (true, false) ^ 2 * f (false, true) ^ 2 ∧
        P ![(true, true), (true, false), (false, true), (false, false)] =
          f (true, true) * f (true, false) * f (false, true) * f (false, false) ∧
        linkageDiseq f ^ 2 =
          P ![(true, true), (true, true), (false, false), (false, false)] +
            P ![(true, false), (true, false), (false, true), (false, true)] -
            2 * P ![(true, true), (true, false), (false, true), (false, false)]) ∧
    ∀ n, 4 ≤ n →
      (∃ c : Bool × Bool → ℕ, ∑ g, c g = n ∧ linkageDiseqSqEstimator c < 0) ∧
      ∀ e : (Bool × Bool → ℕ) → ℝ,
        ∃ c : Bool × Bool → ℕ, ∑ g, c g = n ∧ linkageDiseqSqEstimator c ≠ e c ^ 2 := by
  intro k₁ k₂ k₃
  have hm₁ : Nat.multinomial univ k₁ = 6 := by decide
  have hm₂ : Nat.multinomial univ k₂ = 6 := by decide
  have hm₃ : Nat.multinomial univ k₃ = 24 := by decide
  -- The value at the counts `(1, 1, 1, n - 3)`, which is negative for `n ≥ 4`.
  have hneg : ∀ n, 4 ≤ n →
      ∃ c : Bool × Bool → ℕ, ∑ g, c g = n ∧ linkageDiseqSqEstimator c < 0 := by
    intro n hn
    refine ⟨fun g ↦ if g = (false, false) then n - 3 else 1, ?_, ?_⟩
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      simp
      omega
    · have hsum : (∑ g : Bool × Bool, if g = (false, false) then n - 3 else 1) = n := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool]
        simp
        omega
      have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [linkageDiseqSqEstimator, hsum]
      simp only [Prod.mk.injEq, Bool.true_eq_false, and_false, false_and,
        and_self, ite_true, ite_false, Nat.cast_one, sub_self, mul_zero, zero_mul, zero_add,
        Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat]
      apply div_neg_of_neg_of_pos
      · nlinarith
      · apply mul_pos (mul_pos (mul_pos _ _) _) _ <;> linarith
  refine ⟨?_, ⟨hm₁, hm₂, hm₃⟩, ?_, ?_, ?_, fun n hn ↦ ⟨hneg n hn, fun e ↦ ?_⟩⟩
  · intro c
    have hQ : (((∑ g, c g).choose 4 : ℕ) : ℝ) =
        ((∑ g, c g : ℕ) : ℝ) * (((∑ g, c g : ℕ) : ℝ) - 1) * (((∑ g, c g : ℕ) : ℝ) - 2) *
          (((∑ g, c g : ℕ) : ℝ) - 3) / 24 := by
      rw [eq_div_iff (by norm_num)]
      exact cast_choose_four_mul _
    rw [hm₁, hm₂, hm₃, hQ, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two,
      Nat.cast_choose_two, linkageDiseqSqEstimator]
    set Q := ((∑ g, c g : ℕ) : ℝ) * (((∑ g, c g : ℕ) : ℝ) - 1) * (((∑ g, c g : ℕ) : ℝ) - 2) *
      (((∑ g, c g : ℕ) : ℝ) - 3)
    rw [show ((6 : ℕ) : ℝ) * (Q / 24) = Q / 4 by push_cast; ring,
      show ((24 : ℕ) : ℝ) * (Q / 24) = Q by push_cast; ring, div_div_eq_mul_div,
      div_div_eq_mul_div, ← add_div, ← sub_div]
    congr 1
    ring
  · intro n s c S
    have hS : ∀ k : Bool × Bool → ℕ, ∑ g, k g = 4 → S k = ∏ g, (c g).choose (k g) := by
      intro k hk
      rw [← card_powersetCard_composition s k, hk]
    refine ⟨?_, ?_, ?_⟩
    · rw [hS k₁ (by decide)]
      simp [k₁, Fintype.prod_prod_type, Pi.single_apply]
    · rw [hS k₂ (by decide)]
      simp [k₂, Fintype.prod_prod_type, Pi.single_apply]
    · rw [hS k₃ (by decide)]
      simp [k₃, Fintype.prod_prod_type, mul_assoc]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro k (rfl | rfl | rfl) <;> decide
  · intro f μ _ hf P
    have hP : ∀ a b c d : Bool × Bool, P ![a, b, c, d] = f a * f b * f c * f d := by
      intro a b c d
      simp only [P, measureReal_pi_singleton, hf, Fin.prod_univ_four]
      rfl
    exact ⟨by rw [hP]; ring, by rw [hP]; ring, hP _ _ _ _,
      by rw [hP, hP, hP, linkageDiseq]; ring⟩
  · obtain ⟨c, hc, hlt⟩ := hneg n hn
    exact ⟨c, hc, fun h ↦ (h ▸ hlt).not_ge (sq_nonneg _)⟩

end Domains.Biology.PopulationGenetics.LinkageDiseqSqEstimator
