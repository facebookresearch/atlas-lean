/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rounding-corrected integer decomposition of real-valued masses

A high-resolution mass spectrometer measures the monoisotopic mass `M₀` of a molecule up to an
accuracy `ε`. The candidate sum formulas over element masses `a_1, …, a_n > 0` are the
decompositions of the mass interval `[l, u] = [M₀ - ε, M₀ + ε]`: the vectors of counts
`c : Fin n → ℕ` with `l ≤ ∑ j, a_j c_j ≤ u` (`IsDecomposition`), the solutions of an integer
knapsack (money-changing) equation with real coefficients. Böcker, Letzel, Lipták and Pervukhin
reduce it to integer coefficients: for a blow-up factor `b > 0` they round each mass up to the
integer `⌈b a_j⌉` and widen the integer interval to make up for the rounding. With the relative
rounding errors `Δ_j = (⌈b a_j⌉ - b a_j) / a_j` (`relRoundingError`) and their maximum `Δ`
(`maxRelRoundingError`), every decomposition `c` of `[l, u]` satisfies
`⌈b l⌉ ≤ ∑ j, ⌈b a_j⌉ c_j ≤ ⌊b u + Δ u⌋`. So the integer decompositions over the rounded masses of
the integers of `[⌈b l⌉, ⌊b u + Δ u⌋]`, once those that fail `l ≤ ∑ j, a_j c_j ≤ u` are discarded,
are exactly the decompositions of `[l, u]`.

## Main results

`roundingCorrectedDecomposition_spec` states, for positive masses, `b > 0` and `0 < l ≤ u`:

* that the rounded masses are positive integers and `0 ≤ Δ_j < 1 / a_j`;
* the bounds `⌈b l⌉ ≤ ∑ j, ⌈b a_j⌉ c_j ≤ ⌊b u + Δ u⌋` for every decomposition `c` of `[l, u]`;
* that enumerating the integer decompositions (`intDecompositions`) of the integers of
  `[⌈b l⌉, ⌊b u + Δ u⌋]` and keeping those that satisfy the real inequality returns exactly the
  decompositions of `[l, u]`;
* that the upper bound is attained, by `k` copies of a mass of maximal relative rounding error;
* that the naive interval `[⌈b l⌉, ⌈b u⌉]` holds between `(u - l) b` and `(u - l) b + 2`
  integers, and that the corrected interval `[⌈b l⌉, ⌊b u + Δ u⌋]` holds `⌊b u + Δ u⌋ - ⌈b u⌉`
  integers more, a number in `(Δ u - 2, Δ u]`;
* the example of the elements CHNOPS with `b = 10⁵`: `Δ = Δ_H ≈ 0.4929`, and `492` integers more
  at `u = 1000`.

## Implementation notes

The masses are indexed from `0` (`Fin n`), the source's from `1`, and need not be sorted: the
source's `a_1 < ⋯ < a_n` is a normalization that none of the statements uses. The maximum `Δ` is
the supremum `⨆ j, Δ_j` in `ℝ`. The integer decompositions of `m` are cut out of the vectors with
entries at most `max m 0`, which leaves out none of them when the integer masses are positive
(`mem_intDecompositions`). The masses of the CHNOPS example (`chnopsMass`) are those of ¹H, ¹²C,
¹⁴N, ¹⁶O, ³¹P and ³²S in the AME2003 atomic mass evaluation, which the source cites for isotope
masses; they give the source's `Δ_H(10⁵) = 0.492936`. The six-decimal masses of the source's
Table 1 would give `Δ_H(10⁵) ≈ 0.4961` instead.

## References

* S. Böcker, M. C. Letzel, Zs. Lipták, A. Pervukhin, *SIRIUS: decomposing isotope patterns for
  metabolite identification*, Bioinformatics 25 (2009) 218–224, Sections 2, 3.1 and 3.2,
  doi:10.1093/bioinformatics/btn603.
* G. Audi, A. H. Wapstra, C. Thibault, *The AME2003 atomic mass evaluation (II). Tables, graphs
  and references*, Nuclear Physics A 729 (2003) 337–676.
-/

@[expose] public section

open Finset

namespace Domains.Biology.Omics.MassDecompositionRounding

variable {n : ℕ}

/-- **Decompositions of a mass interval over real element masses.** For element masses
`a : Fin n → ℝ` and a mass interval `[l, u]`, a vector of counts `c : Fin n → ℕ` is a
decomposition of `[l, u]` when `l ≤ ∑ j, a j * c j ≤ u`: a solution in non-negative integers of
the knapsack (money-changing) equation `∑ j, a j * c j ∈ [l, u]` with real coefficients.

Source: S. Böcker, M. C. Letzel, Zs. Lipták, A. Pervukhin, "SIRIUS: decomposing isotope patterns
for metabolite identification", Bioinformatics 25 (2009) 218–224, Section 3.1, Eq. (1). -/
def IsDecomposition (a : Fin n → ℝ) (l u : ℝ) (c : Fin n → ℕ) : Prop :=
  l ≤ ∑ j, a j * c j ∧ ∑ j, a j * c j ≤ u

noncomputable instance (a : Fin n → ℝ) (l u : ℝ) : DecidablePred (IsDecomposition a l u) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **Relative rounding errors of blown-up element masses.** For a blow-up factor `b` and element
masses `a : Fin n → ℝ`, mass `j` is rounded up to the integer `⌈b a_j⌉`, and its relative rounding
error is `Δ_j = (⌈b a_j⌉ - b a_j) / a_j`, with Lean's convention `x / 0 = 0` for a zero mass.

Source: S. Böcker, M. C. Letzel, Zs. Lipták, A. Pervukhin, "SIRIUS: decomposing isotope patterns
for metabolite identification", Bioinformatics 25 (2009) 218–224, Section 3.1. -/
noncomputable def relRoundingError (b : ℝ) (a : Fin n → ℝ) (j : Fin n) : ℝ :=
  (⌈b * a j⌉ - b * a j) / a j

/-- **Maximal relative rounding error of blown-up element masses.** For a blow-up factor `b` and
element masses `a : Fin n → ℝ`, `Δ = ⨆ j, Δ_j` is the supremum, in `ℝ`, of the relative rounding
errors `Δ_j = relRoundingError b a j` of the masses, with Mathlib's convention that the supremum of
no reals (`n = 0`) is `0`.

Source: S. Böcker, M. C. Letzel, Zs. Lipták, A. Pervukhin, "SIRIUS: decomposing isotope patterns
for metabolite identification", Bioinformatics 25 (2009) 218–224, Section 3.1, which takes the
maximum of the `Δ_j`. -/
noncomputable def maxRelRoundingError (b : ℝ) (a : Fin n → ℝ) : ℝ :=
  ⨆ j, relRoundingError b a j

-- The integer decompositions of an integer `m` over integer masses `a'`: the vectors
-- `c : Fin n → ℕ` with entries at most `max m 0` and `∑ j, a' j * c j = m`.
def intDecompositions (a' : Fin n → ℤ) (m : ℤ) : Finset (Fin n → ℕ) :=
  {c ∈ Fintype.piFinset fun _ => range (m.toNat + 1) | ∑ j, a' j * c j = m}

-- The monoisotopic masses, in daltons, of hydrogen, carbon, nitrogen, oxygen, phosphorus and
-- sulfur: the atomic masses of ¹H, ¹²C, ¹⁴N, ¹⁶O, ³¹P and ³²S in the AME2003 atomic mass
-- evaluation (G. Audi, A. H. Wapstra, C. Thibault, Nuclear Physics A 729 (2003) 337–676).
noncomputable def chnopsMass : Fin 6 → ℝ :=
  ![1.00782503207, 12, 14.00307400478, 15.99491461956, 30.973761629, 31.972070999]

/-! ### Rounding errors -/

section Rounding

variable {a : Fin n → ℝ} {b : ℝ}

-- `⌈b a_j⌉ = b a_j + Δ_j a_j` for a nonzero mass.
lemma ceil_eq_add_relRoundingError_mul (j : Fin n) (h : a j ≠ 0) :
    (⌈b * a j⌉ : ℝ) = b * a j + relRoundingError b a j * a j := by
  rw [relRoundingError, div_mul_cancel₀ _ h]
  ring

lemma relRoundingError_nonneg (j : Fin n) (h : 0 < a j) : 0 ≤ relRoundingError b a j :=
  div_nonneg (sub_nonneg.2 (Int.le_ceil _)) h.le

lemma relRoundingError_lt_one_div (j : Fin n) (h : 0 < a j) : relRoundingError b a j < 1 / a j :=
  div_lt_div_of_pos_right (by linarith [Int.ceil_lt_add_one (b * a j)]) h

lemma relRoundingError_le_maxRelRoundingError (j : Fin n) :
    relRoundingError b a j ≤ maxRelRoundingError b a :=
  le_ciSup (Finite.bddAbove_range _) j

lemma maxRelRoundingError_nonneg (ha : ∀ j, 0 < a j) : 0 ≤ maxRelRoundingError b a :=
  Real.iSup_nonneg fun j => relRoundingError_nonneg j (ha j)

lemma exists_relRoundingError_eq_maxRelRoundingError (hn : 0 < n) :
    ∃ j, relRoundingError b a j = maxRelRoundingError b a :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exists_eq_ciSup_of_finite

-- The rounded mass of `c` is at least `b` times its mass.
lemma mul_sum_le_sum_ceil (c : Fin n → ℕ) :
    b * ∑ j, a j * c j ≤ ∑ j, (⌈b * a j⌉ : ℝ) * c j := by
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Int.le_ceil _) (Nat.cast_nonneg _)

-- The rounded mass of `c` is at most `b + Δ` times its mass.
lemma sum_ceil_le_mul_sum (ha : ∀ j, 0 < a j) (c : Fin n → ℕ) :
    ∑ j, (⌈b * a j⌉ : ℝ) * c j ≤ (b + maxRelRoundingError b a) * ∑ j, a j * c j := by
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [ceil_eq_add_relRoundingError_mul j (ha j).ne', ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have := mul_le_mul_of_nonneg_right
    (relRoundingError_le_maxRelRoundingError (b := b) (a := a) j) (ha j).le
  rw [add_mul]
  linarith

end Rounding

/-! ### Decompositions of the widened integer interval -/

section Bounds

variable {a : Fin n → ℝ} {b l u : ℝ} {c : Fin n → ℕ}

lemma ceil_mul_le_sum_ceil (hb : 0 ≤ b) (hc : IsDecomposition a l u c) :
    ⌈b * l⌉ ≤ ∑ j, ⌈b * a j⌉ * c j := by
  rw [Int.ceil_le]
  push_cast
  exact (mul_le_mul_of_nonneg_left hc.1 hb).trans (mul_sum_le_sum_ceil c)

lemma sum_ceil_le_floor (ha : ∀ j, 0 < a j) (hb : 0 ≤ b) (hc : IsDecomposition a l u c) :
    ∑ j, ⌈b * a j⌉ * c j ≤ ⌊b * u + maxRelRoundingError b a * u⌋ := by
  rw [Int.le_floor]
  push_cast
  calc ∑ j, (⌈b * a j⌉ : ℝ) * c j ≤ (b + maxRelRoundingError b a) * ∑ j, a j * c j :=
        sum_ceil_le_mul_sum ha c
    _ ≤ (b + maxRelRoundingError b a) * u :=
        mul_le_mul_of_nonneg_left hc.2 (add_nonneg hb (maxRelRoundingError_nonneg ha))
    _ = b * u + maxRelRoundingError b a * u := by ring

lemma mem_intDecompositions {a' : Fin n → ℤ} (ha' : ∀ j, 0 < a' j) {m : ℤ} :
    c ∈ intDecompositions a' m ↔ ∑ j, a' j * c j = m := by
  simp only [intDecompositions, mem_filter, Fintype.mem_piFinset, mem_range,
    and_iff_right_iff_imp]
  intro h j
  have h1 : (c j : ℤ) ≤ a' j * c j :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by have := ha' j; omega)
  have h2 : a' j * c j ≤ m :=
    h ▸ single_le_sum (fun i _ => mul_nonneg (ha' i).le (Nat.cast_nonneg _)) (mem_univ j)
  omega

end Bounds

/-! ### The number of integers of the two intervals -/

section Counts

variable {b l u δ : ℝ}

-- The naive interval `[⌈b l⌉, ⌈b u⌉]` holds `⌈b u⌉ + 1 - ⌈b l⌉` integers.
lemma card_Icc_ceil_ceil (hb : 0 ≤ b) (hlu : l ≤ u) :
    (#(Icc ⌈b * l⌉ ⌈b * u⌉) : ℤ) = ⌈b * u⌉ + 1 - ⌈b * l⌉ :=
  Int.card_Icc_of_le _ _ <|
    (Int.ceil_mono (mul_le_mul_of_nonneg_left hlu hb)).trans (le_add_of_nonneg_right zero_le_one)

-- The widened interval `[⌈b l⌉, ⌊b u + δ⌋]`, for `δ ≥ 0`, holds `⌊b u + δ⌋ - ⌈b u⌉` integers more
-- than the naive one.
lemma card_Icc_ceil_floor_sub_card_Icc_ceil_ceil (hb : 0 ≤ b) (hlu : l ≤ u) (hδ : 0 ≤ δ) :
    (#(Icc ⌈b * l⌉ ⌊b * u + δ⌋) : ℤ) - #(Icc ⌈b * l⌉ ⌈b * u⌉) = ⌊b * u + δ⌋ - ⌈b * u⌉ := by
  have hle : ⌈b * l⌉ ≤ ⌊b * u + δ⌋ + 1 := by
    have := Int.ceil_le_floor_add_one (b * l)
    have := Int.floor_mono ((mul_le_mul_of_nonneg_left hlu hb).trans (le_add_of_nonneg_right hδ))
    omega
  rw [Int.card_Icc_of_le _ _ hle, card_Icc_ceil_ceil hb hlu]
  ring

end Counts

/-! ### The CHNOPS example -/

-- The relative rounding errors of the CHNOPS masses for `b = 10⁵`.
lemma relRoundingError_chnopsMass :
    relRoundingError (10 ^ 5) chnopsMass =
      ![(100783 - 100782.503207) / 1.00782503207, 0, (1400308 - 1400307.400478) / 14.00307400478,
        (1599492 - 1599491.461956) / 15.99491461956, (3097377 - 3097376.1629) / 30.973761629,
        (3197208 - 3197207.0999) / 31.972070999] := by
  funext j
  fin_cases j <;> norm_num [relRoundingError, chnopsMass]

lemma maxRelRoundingError_chnopsMass :
    maxRelRoundingError (10 ^ 5) chnopsMass = relRoundingError (10 ^ 5) chnopsMass 0 := by
  refine le_antisymm (ciSup_le fun j => ?_) (relRoundingError_le_maxRelRoundingError 0)
  rw [relRoundingError_chnopsMass]
  fin_cases j <;> norm_num

/-! ### The main theorem -/

/-- **Rounding-corrected integer decomposition of real-valued masses.** Let `a : Fin n → ℝ` be
positive element masses, in any order, `b > 0` a blow-up factor and `[l, u]` a mass interval with
`0 < l ≤ u`. Write `Δ_j = relRoundingError b a j = (⌈b a_j⌉ - b a_j) / a_j` for the relative
rounding errors and `Δ = maxRelRoundingError b a = ⨆ j, Δ_j` for their supremum. Then:

* every rounded mass `⌈b a_j⌉` is a positive integer, and `0 ≤ Δ_j < 1 / a_j`;
* every decomposition `c` of `[l, u]` (`IsDecomposition a l u c`) satisfies
  `⌈b l⌉ ≤ ∑ j, ⌈b a_j⌉ c_j ≤ ⌊b u + Δ u⌋`;
* for every integer `m`, the finite set `intDecompositions (fun j => ⌈b a_j⌉) m` of the vectors
  `c : Fin n → ℕ` with entries at most `max m 0` and `∑ j, ⌈b a_j⌉ c_j = m` contains every
  `c : Fin n → ℕ` with `∑ j, ⌈b a_j⌉ c_j = m`, so it is the set of integer decompositions of `m`
  over the rounded masses; taking these sets for all integers `m` with `⌈b l⌉ ≤ m ≤ ⌊b u + Δ u⌋`
  and keeping the vectors `c` with `l ≤ ∑ j, a_j c_j ≤ u` gives exactly the decompositions of
  `[l, u]`;
* the upper bound is attained: if `n ≥ 1`, some mass `a_j` has `Δ_j = Δ`, and for every `k : ℕ`
  and every `l' ≤ k a_j` the vector `c = k e_j` (`Pi.single j k`) is a decomposition of
  `[l', k a_j]` with `∑ i, ⌈b a_i⌉ c_i = b u' + Δ u' = ⌊b u' + Δ u'⌋` for `u' = k a_j`;
* the naive rounded interval `[⌈b l⌉, ⌈b u⌉]` holds more than `(u - l) b` and fewer than
  `(u - l) b + 2` integers, and the corrected interval `[⌈b l⌉, ⌊b u + Δ u⌋]` holds
  `⌊b u + Δ u⌋ - ⌈b u⌉` integers more than it (fewer if this is negative), a number in
  `(Δ u - 2, Δ u]`, whatever the width `u - l`;
* for the masses `chnopsMass` of hydrogen, carbon, nitrogen, oxygen, phosphorus and sulfur
  (`1.00782503207`, `12`, `14.00307400478`, `15.99491461956`, `30.973761629` and `31.972070999`
  daltons) and `b = 10⁵`, `Δ = Δ_H` with `0.4929 < Δ_H < 0.493`, and for `u = 1000` and every
  `l ≤ 1000` the corrected interval holds `492` integers more than the naive one.

Source: S. Böcker, M. C. Letzel, Zs. Lipták, A. Pervukhin, "SIRIUS: decomposing isotope patterns
for metabolite identification", Bioinformatics 25 (2009) 218–224, Section 3.1, which states
`0 ≤ Δ_j ≤ 1 / a_j`, the two bounds, that false positives are sorted out by checking the real
inequality, that the upper bound is tight, that the correction adds about `Δ u` integers to the
`(u - l) b` of the naive interval, independently of `u - l`, and, for CHNOPS and `b = 10⁵`,
`Δ = Δ_H = 0.492936` and `492` more integers at `M₀ = 1000`. The masses are the AME2003 atomic
masses (G. Audi, A. H. Wapstra, C. Thibault, Nuclear Physics A 729 (2003) 337–676), which the
source cites for isotope masses (Section 2). The strict bound `Δ_j < 1 / a_j`, the positivity of
the rounded masses, the exact counts, the finite enumeration and the vectors attaining the bound
are not in the source. -/
theorem roundingCorrectedDecomposition_spec {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) {b : ℝ}
    (hb : 0 < b) {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    (∀ j, 0 < ⌈b * a j⌉ ∧ 0 ≤ relRoundingError b a j ∧ relRoundingError b a j < 1 / a j) ∧
    (∀ c, IsDecomposition a l u c →
      ⌈b * l⌉ ≤ ∑ j, ⌈b * a j⌉ * c j ∧
        ∑ j, ⌈b * a j⌉ * c j ≤ ⌊b * u + maxRelRoundingError b a * u⌋) ∧
    (∀ m c, c ∈ intDecompositions (fun j => ⌈b * a j⌉) m ↔ ∑ j, ⌈b * a j⌉ * c j = m) ∧
    (∀ c, c ∈ {c ∈ (Icc ⌈b * l⌉ ⌊b * u + maxRelRoundingError b a * u⌋).biUnion
          (intDecompositions fun j => ⌈b * a j⌉) | IsDecomposition a l u c} ↔
        IsDecomposition a l u c) ∧
    (0 < n → ∃ j, relRoundingError b a j = maxRelRoundingError b a ∧
      ∀ (k : ℕ) (l' : ℝ), l' ≤ k * a j →
        IsDecomposition a l' (k * a j) (Pi.single j k) ∧
        ((∑ i, ⌈b * a i⌉ * (Pi.single j k : Fin n → ℕ) i : ℤ) : ℝ) =
          b * (k * a j) + maxRelRoundingError b a * (k * a j) ∧
        ∑ i, ⌈b * a i⌉ * (Pi.single j k : Fin n → ℕ) i =
          ⌊b * (k * a j) + maxRelRoundingError b a * (k * a j)⌋) ∧
    ((u - l) * b < #(Icc ⌈b * l⌉ ⌈b * u⌉) ∧ (#(Icc ⌈b * l⌉ ⌈b * u⌉) : ℝ) < (u - l) * b + 2) ∧
    ((#(Icc ⌈b * l⌉ ⌊b * u + maxRelRoundingError b a * u⌋) : ℤ) - #(Icc ⌈b * l⌉ ⌈b * u⌉) =
        ⌊b * u + maxRelRoundingError b a * u⌋ - ⌈b * u⌉ ∧
      maxRelRoundingError b a * u - 2 < ⌊b * u + maxRelRoundingError b a * u⌋ - ⌈b * u⌉ ∧
      ((⌊b * u + maxRelRoundingError b a * u⌋ - ⌈b * u⌉ : ℤ) : ℝ) ≤
        maxRelRoundingError b a * u) ∧
    (maxRelRoundingError (10 ^ 5) chnopsMass = relRoundingError (10 ^ 5) chnopsMass 0 ∧
      0.4929 < relRoundingError (10 ^ 5) chnopsMass 0 ∧
      relRoundingError (10 ^ 5) chnopsMass 0 < 0.493 ∧
      ∀ l' ≤ (1000 : ℝ),
        (#(Icc ⌈(10 ^ 5 : ℝ) * l'⌉
            ⌊(10 ^ 5 : ℝ) * 1000 + maxRelRoundingError (10 ^ 5) chnopsMass * 1000⌋) : ℤ) -
          #(Icc ⌈(10 ^ 5 : ℝ) * l'⌉ ⌈(10 ^ 5 : ℝ) * 1000⌉) = 492) := by
  have hΔ0 : 0 ≤ maxRelRoundingError b a := maxRelRoundingError_nonneg ha
  have ha' : ∀ j, 0 < ⌈b * a j⌉ := fun j => Int.ceil_pos.2 (mul_pos hb (ha j))
  refine ⟨fun j => ⟨ha' j, relRoundingError_nonneg j (ha j), relRoundingError_lt_one_div j (ha j)⟩,
    fun c hc => ⟨ceil_mul_le_sum_ceil hb.le hc, sum_ceil_le_floor ha hb.le hc⟩,
    fun m c => mem_intDecompositions ha', fun c => ?_, fun hn => ?_, ?_, ?_, ?_⟩
  · -- Enumerating and filtering returns exactly the decompositions.
    rw [mem_filter, and_iff_right_iff_imp]
    intro hc
    exact mem_biUnion.2
      ⟨_, mem_Icc.2 ⟨ceil_mul_le_sum_ceil hb.le hc, sum_ceil_le_floor ha hb.le hc⟩,
        (mem_intDecompositions ha').2 rfl⟩
  · -- The upper bound is attained by `k` copies of a mass of maximal relative rounding error.
    obtain ⟨j, hj⟩ := exists_relRoundingError_eq_maxRelRoundingError (b := b) (a := a) hn
    refine ⟨j, hj, fun k l' hl' => ?_⟩
    have hsum_a : ∑ i, a i * ((Pi.single j k : Fin n → ℕ) i : ℝ) = k * a j := by
      rw [sum_eq_single j (fun i _ hi => by simp [hi]) (by simp), mul_comm]
      simp
    have hsum : ∑ i, ⌈b * a i⌉ * ((Pi.single j k : Fin n → ℕ) i : ℤ) = ⌈b * a j⌉ * k := by
      rw [sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp
    have hreal : ((⌈b * a j⌉ * k : ℤ) : ℝ) =
        b * (k * a j) + maxRelRoundingError b a * (k * a j) := by
      push_cast
      rw [ceil_eq_add_relRoundingError_mul j (ha j).ne', hj]
      ring
    refine ⟨⟨hsum_a ▸ hl', hsum_a.le⟩, by rw [hsum, hreal], ?_⟩
    rw [hsum, ← hreal, Int.floor_intCast]
  · -- The number of integers of the naive interval.
    have hcard : (#(Icc ⌈b * l⌉ ⌈b * u⌉) : ℝ) = ⌈b * u⌉ + 1 - ⌈b * l⌉ := by
      rw [← Int.cast_natCast, card_Icc_ceil_ceil hb.le hlu]
      push_cast
      ring
    rw [hcard]
    have h1 := Int.le_ceil (b * u)
    have h2 := Int.ceil_lt_add_one (b * u)
    have h3 := Int.le_ceil (b * l)
    have h4 := Int.ceil_lt_add_one (b * l)
    constructor <;> nlinarith
  · -- The number of integers the correction adds.
    refine ⟨card_Icc_ceil_floor_sub_card_Icc_ceil_ceil hb.le hlu
      (mul_nonneg hΔ0 (hl.le.trans hlu)), ?_, ?_⟩
    · have h1 := Int.sub_one_lt_floor (b * u + maxRelRoundingError b a * u)
      have h2 := Int.ceil_lt_add_one (b * u)
      linarith
    · have h1 := Int.floor_le (b * u + maxRelRoundingError b a * u)
      have h2 := Int.le_ceil (b * u)
      push_cast
      linarith
  · -- The CHNOPS example.
    have hΔ : 0 ≤ maxRelRoundingError (10 ^ 5) chnopsMass * 1000 :=
      mul_nonneg (maxRelRoundingError_nonneg fun j => by fin_cases j <;> norm_num [chnopsMass])
        (by norm_num)
    refine ⟨maxRelRoundingError_chnopsMass, ?_, ?_, fun l' hl' => ?_⟩
    · rw [relRoundingError_chnopsMass]
      norm_num
    · rw [relRoundingError_chnopsMass]
      norm_num
    · rw [card_Icc_ceil_floor_sub_card_Icc_ceil_ceil (by norm_num) hl' hΔ,
        maxRelRoundingError_chnopsMass, relRoundingError_chnopsMass]
      norm_num

end Domains.Biology.Omics.MassDecompositionRounding
