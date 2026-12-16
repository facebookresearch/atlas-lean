/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.TFAE
public import MathlibExt.Probability.FiniteProbability
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.TFAE

/-!
# Distribution uniformity of congruence-derivative matrices

A DNA sequence of length `n` is a word `s : Fin n → Fin 4`, with the nucleotides numbered
`0 = A`, `1 = C`, `2 = G`, `3 = T` as in `Domains.Biology.Phylogenetics.SubstitutionModels`. For a
candidate period `p`, the congruence-derivative (CD) matrix counts, for each nucleotide `α` and
each residue `j` modulo `p`, the positions `k` with `s k = α` and `k ≡ j (mod p)`. Yin (2016)
measures how unevenly the nucleotides are spread over the periodic positions by the distribution
uniformity `DU(p)`, the sum of the squared deviations of the `4p` entries of the CD matrix from
`n / (4p)`, and reads the consensus repeat unit, the copy number and the perfect level of a
tandem repeat off the CD matrix.

`distributionUniformity` defines the CD matrix (`distributionUniformity.cdMatrix`), `DU(p)`, its
normalized form `NDU(p) = DU(p) / n` (`distributionUniformity.normalized`), the copy number
`CP(p) = n / p` (`distributionUniformity.copyNumber`), the perfect level
`PR(p) = (∑_j max_α f_{α,j}) / n` (`distributionUniformity.perfectLevel`) and the consensus
repeat units (`distributionUniformity.IsConsensus`).

## Main results

`distributionUniformity_spec` states, for a period `p ≥ 1`:

* the `4p` entries of the CD matrix sum to `n`, their mean is `n / (4p)`, and `DU(p)` is `4p`
  times their variance; `DU(p) = 0` exactly when every entry equals `n / (4p)`;
* consensus repeat units exist; the entries of a column off a letter count the positions of the
  column that do not carry that letter, and for a consensus repeat unit `PR(p)` is the fraction
  of positions that match it;
* if `p ∣ n`, every column sums to `n / p`, and for `n ≥ 1`, `NDU(p) ≤ (3/4) CP(p)`, with equality
  exactly when every column is concentrated on one nucleotide, exactly when `s` is a perfect
  tandem repeat of a unit of length `p`, and exactly when `PR(p) = 1`.

## Implementation notes

Positions and columns are numbered from `0`, the source's from `1`: position `k : Fin n` is the
source's position `k + 1`, column `j : Fin p` is its column `j + 1`, and position `k + 1` falls
in column `j + 1` when `k + 1 ≡ j + 1 (mod p)`, that is, when `k % p = j`. The variance of the
entries is ATLAS's divide-by-`4p` variance `MathlibExt.Probability.FiniteProbability.sampleVar`.
The bound rests on `∑_α f_{α,j}² ≤ (∑_α f_{α,j})²` (`Finset.sum_sq_le_sq_sum_of_nonneg`), with
equality exactly when the column has at most one nonzero entry. It needs `p ∣ n`, which the
source's range `[0, 3n²/(4p)]` of `DU(p)` omits: for `AAA` and `p = 2`, `NDU(2) = 31/24` exceeds
`(3/4) CP(2) = 9/8`.

## References

* C. Yin, *Identification of repeats in DNA sequences using nucleotide distribution uniformity*,
  arXiv:1608.00567 (2016), Section 2: Definitions 2.1–2.6, Eqs. (1)–(10) and Fig. 1. Published in
  J. Theor. Biol. 412 (2017), 138–145, <https://doi.org/10.1016/j.jtbi.2016.10.013>; this file
  cites the arXiv version's numbering.
-/

@[expose] public section

open Finset

namespace Domains.Biology.Omics.NucleotideDistributionUniformity

variable {n : ℕ}

/-- **Distribution uniformity of congruence-derivative matrices for tandem repeat detection.**
Let `s : Fin n → Fin 4` be a DNA sequence of length `n`, with the nucleotides numbered `0 = A`,
`1 = C`, `2 = G`, `3 = T`, and let `p` be a candidate period. Positions and columns are numbered
from `0`: position `k : Fin n` is the source's position `k + 1` and column `j : Fin p` its column
`j + 1`. Position `k + 1` falls in column `j + 1` when `k + 1 ≡ j + 1 (mod p)`, that is, when
`k % p = j`, as in the source's text and Fig. 1; read literally, its Eq. (1), `mod(k, p) = j` for
`j = 1, …, p`, would leave column `p` empty.

* The **congruence-derivative (CD) matrix** `cdMatrix s p` is the `4 × p` matrix whose entry
  `f_{α,j} = cdMatrix s p α j` is the number of positions `k` with `s k = α` and `k % p = j`.
* The **distribution uniformity** of `s` at period `p` is
  `DU(p) = ∑_α ∑_j (f_{α,j} - n / (4p))²`.
* Its **normalized form** is `NDU(p) = DU(p) / n` (`normalized`), the **copy number** is
  `CP(p) = n / p` (`copyNumber`), and the **perfect level** is
  `PR(p) = (∑_j max_α f_{α,j}) / n` (`perfectLevel`).
* A word `d : Fin p → Fin 4` is a **consensus repeat unit** (`IsConsensus`) when each letter `d j`
  is a most frequent nucleotide of column `j`: `f_{α,j} ≤ f_{d j, j}` for every `α`.

Divisions follow Lean's convention `x / 0 = 0`, which matters only when `n = 0` or `p = 0`; the
source takes `n ≥ 1` and `p ≥ 1`.

Source: C. Yin, "Identification of repeats in DNA sequences using nucleotide distribution
uniformity", arXiv:1608.00567 (2016), Section 2, Definitions 2.1–2.6; published in
J. Theor. Biol. 412 (2017) 138–145, doi:10.1016/j.jtbi.2016.10.013, cited here with the arXiv
version's numbering. -/
noncomputable def distributionUniformity (s : Fin n → Fin 4) (p : ℕ) : ℝ :=
  ∑ α, ∑ j, ((cdMatrix s p α j : ℝ) - n / (4 * p)) ^ 2
where
  /-- The **congruence-derivative (CD) matrix** of `s` at period `p`: its entry `f_{α,j}` is the
  number of positions `k` with `s k = α` and `k % p = j`. -/
  cdMatrix (s : Fin n → Fin 4) (p : ℕ) (α : Fin 4) (j : Fin p) : ℕ :=
    #{k : Fin n | s k = α ∧ (k : ℕ) % p = j}
  /-- The **normalized distribution uniformity** `NDU(p) = DU(p) / n` of `s` at period `p`. -/
  normalized (s : Fin n → Fin 4) (p : ℕ) : ℝ := distributionUniformity s p / n
  /-- The **copy number** `CP(p) = n / p` of a sequence of length `n` at period `p`. -/
  copyNumber (n p : ℕ) : ℝ := n / p
  /-- The **perfect level** `PR(p) = (∑_j max_α f_{α,j}) / n` of `s` at period `p`. -/
  perfectLevel (s : Fin n → Fin 4) (p : ℕ) : ℝ :=
    (∑ j, univ.sup fun α => cdMatrix s p α j : ℕ) / n
  /-- `d` is a **consensus repeat unit** of `s` at period `p`: each letter `d j` is a most
  frequent nucleotide of column `j` of the CD matrix. -/
  IsConsensus (s : Fin n → Fin 4) (p : ℕ) (d : Fin p → Fin 4) : Prop :=
    ∀ j α, cdMatrix s p α j ≤ cdMatrix s p (d j) j

open distributionUniformity
open MathlibExt.Probability.FiniteProbability (sampleMean sampleVar sampleMean_eq_sum_div)

/-! ### Counting lemmas for families of natural numbers -/

-- For natural numbers, `∑ xᵢ² = (∑ xᵢ)²` exactly when at most one `xᵢ` is nonzero.
private lemma sum_sq_eq_sq_sum_iff {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℕ) :
    ∑ i, x i ^ 2 = (∑ i, x i) ^ 2 ↔ ∃ i, ∀ i', i' ≠ i → x i' = 0 := by
  classical
  have key : (∑ i, x i) ^ 2 = ∑ i, x i ^ 2 + ∑ i, ∑ i' ∈ univ.erase i, x i * x i' := by
    rw [sq, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_sum_erase _ _ (mem_univ i), sq]
  rw [key, left_eq_add, sum_eq_zero_iff]
  simp only [mem_univ, true_implies, sum_eq_zero_iff, mem_erase, ne_eq, and_true, mul_eq_zero]
  constructor
  · intro h
    by_cases hx : ∃ i, x i ≠ 0
    · obtain ⟨i, hi⟩ := hx
      exact ⟨i, fun i' hi' => (h i i' hi').resolve_left hi⟩
    · simp only [ne_eq, not_exists, not_not] at hx
      exact ⟨Classical.arbitrary ι, fun i' _ => hx i'⟩
  · rintro ⟨i₀, h⟩ i i' hii'
    by_cases hi : i = i₀
    · exact Or.inr (h i' (hi ▸ hii'))
    · exact Or.inl (h i hi)

-- For natural numbers, `max xᵢ = ∑ xᵢ` exactly when at most one `xᵢ` is nonzero.
private lemma sup_eq_sum_iff {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℕ) :
    univ.sup x = ∑ i, x i ↔ ∃ i, ∀ i', i' ≠ i → x i' = 0 := by
  classical
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := exists_mem_eq_sup univ univ_nonempty x
    refine ⟨i, fun i' hi' => ?_⟩
    have hsum := add_sum_erase univ x (mem_univ i)
    rw [← h, hi, add_eq_left, sum_eq_zero_iff] at hsum
    exact hsum i' (mem_erase.2 ⟨hi', mem_univ i'⟩)
  · rintro ⟨i, hi⟩
    rw [← add_sum_erase univ x (mem_univ i),
      sum_eq_zero fun i' hi' => hi i' (ne_of_mem_erase hi'), add_zero]
    refine le_antisymm (Finset.sup_le fun i' _ => ?_) (le_sup (mem_univ i))
    by_cases h : i' = i
    · rw [h]
    · rw [hi i' h]
      exact Nat.zero_le _

-- If the entries `x α` of a column sum to `c`, then `∑_α (x α - c/4)² = ∑_α (x α)² - c²/4`.
private lemma sum_sq_sub_quarter {x : Fin 4 → ℝ} {c : ℝ} (hx : ∑ α, x α = c) :
    ∑ α, (x α - c / 4) ^ 2 = ∑ α, x α ^ 2 - c ^ 2 / 4 := by
  simp only [Fin.sum_univ_four] at hx ⊢
  linear_combination (-(c / 2)) * hx

namespace distributionUniformity

variable (s : Fin n → Fin 4) {p : ℕ}

lemma cdMatrix_apply (α : Fin 4) (j : Fin p) :
    cdMatrix s p α j = #{k : Fin n | s k = α ∧ (k : ℕ) % p = j} :=
  rfl

/-! ### Columns and the total of the CD matrix -/

/-- For a set `t` of letters, the entries `f_{α,j}` of column `j` with `α ∈ t` add up to the
number of positions `k` with `k % p = j` and `s k ∈ t`. -/
private lemma sum_cdMatrix_eq_card_filter_mem (t : Finset (Fin 4)) (j : Fin p) :
    ∑ α ∈ t, cdMatrix s p α j = #{k : Fin n | (k : ℕ) % p = j ∧ s k ∈ t} := by
  have h := sum_card_fiberwise_eq_card_filter (univ.filter fun k : Fin n => (k : ℕ) % p = j) t s
  simp_rw [filter_filter] at h
  simpa only [cdMatrix_apply, and_comm] using h

-- Column `j` of the CD matrix sums to the number of positions `k` with `k % p = j`.
lemma sum_cdMatrix_apply (j : Fin p) :
    ∑ α, cdMatrix s p α j = #{k : Fin n | (k : ℕ) % p = j} := by
  simpa using sum_cdMatrix_eq_card_filter_mem s univ j

/-- For `p ≥ 1` and a decidable predicate `P` on positions, the number of positions `k`
satisfying `P` is the sum over the columns `j` of the number of positions `k` with
`k % p = j` satisfying `P`. -/
private lemma card_filter_eq_sum_card_filter_mod (hp : 0 < p) (P : Fin n → Prop)
    [DecidablePred P] :
    #{k : Fin n | P k} = ∑ j : Fin p, #{k : Fin n | (k : ℕ) % p = j ∧ P k} := by
  rw [card_eq_sum_card_fiberwise (f := fun k : Fin n => (⟨k.val % p, Nat.mod_lt _ hp⟩ : Fin p))
    (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun j _ => ?_
  rw [filter_filter]
  exact congrArg card (filter_congr fun k _ => by rw [Fin.ext_iff, and_comm])

-- The entries of the CD matrix sum to `n`.
lemma sum_sum_cdMatrix (hp : 0 < p) : ∑ α, ∑ j, cdMatrix s p α j = n := by
  rw [sum_comm]
  simp_rw [sum_cdMatrix_apply]
  simpa using (card_filter_eq_sum_card_filter_mod hp fun _ : Fin n => True).symm

-- If `p ∣ n`, every residue class modulo `p` holds `n / p` positions.
private lemma card_filter_mod_eq (hp : 0 < p) (hpn : p ∣ n) (j : Fin p) :
    #{k : Fin n | (k : ℕ) % p = j} = n / p := by
  have h : #{k : Fin n | (k : ℕ) % p = j} = #{x ∈ range n | x ≡ j [MOD p]} := by
    rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, filter_map, card_map]
    refine congrArg card (filter_congr fun k _ => ?_)
    simp [Nat.ModEq, Nat.mod_eq_of_lt j.isLt]
  rw [h, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hp, Nat.mod_eq_zero_of_dvd hpn]
  simp

-- If `p ∣ n`, every column of the CD matrix sums to `n / p`.
lemma sum_cdMatrix_apply_of_dvd (hp : 0 < p) (hpn : p ∣ n) (j : Fin p) :
    ∑ α, cdMatrix s p α j = n / p := by
  rw [sum_cdMatrix_apply, card_filter_mod_eq hp hpn]

end distributionUniformity

/-! ### The distribution uniformity -/

section

variable (s : Fin n → Fin 4) {p : ℕ}

-- `DU(p) = ∑_{α,j} f_{α,j}² - n² / (4p)` (the source's Eq. (3)).
lemma distributionUniformity_eq_sum_sq_sub (hp : 0 < p) :
    distributionUniformity s p = ∑ α, ∑ j, (cdMatrix s p α j : ℝ) ^ 2 - n ^ 2 / (4 * p) := by
  have hsum : ∑ α, ∑ j, (cdMatrix s p α j : ℝ) = n := by
    exact_mod_cast sum_sum_cdMatrix s hp
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hexp : ∀ x : ℝ,
      (x - n / (4 * p)) ^ 2 = x ^ 2 - 2 * (n / (4 * p)) * x + (n / (4 * p)) ^ 2 := fun x => by
    ring
  simp only [distributionUniformity, hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

-- With `c = n / p`, if `p ∣ n` then `DU(p) = ∑_j (∑_α f_{α,j}² - c² / 4)`.
lemma distributionUniformity_eq_sum_col (hp : 0 < p) (hpn : p ∣ n) :
    distributionUniformity s p =
      ∑ j, (∑ α, (cdMatrix s p α j : ℝ) ^ 2 - ((n / p : ℕ) : ℝ) ^ 2 / 4) := by
  have hc : (n : ℝ) / (4 * p) = ((n / p : ℕ) : ℝ) / 4 := by
    rw [Nat.cast_div hpn (Nat.cast_ne_zero.2 hp.ne')]
    ring
  rw [distributionUniformity, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [hc]
  exact sum_sq_sub_quarter (by exact_mod_cast sum_cdMatrix_apply_of_dvd s hp hpn j)

end

namespace distributionUniformity

variable (s : Fin n → Fin 4) {p : ℕ}

-- If `p ∣ n` and `n ≥ 1`, then `NDU(p) ≤ (3/4) CP(p)`, with equality exactly when every column of
-- the CD matrix has at most one nonzero entry.
lemma normalized_le_and_eq_iff (hp : 0 < p) (hpn : p ∣ n) (hn : 0 < n) :
    normalized s p ≤ 3 / 4 * copyNumber n p ∧
      (normalized s p = 3 / 4 * copyNumber n p ↔
        ∀ j, ∃ α, ∀ β, β ≠ α → cdMatrix s p β j = 0) := by
  obtain ⟨c, rfl⟩ := hpn
  have hc : 0 < c := Nat.pos_of_mul_pos_left hn
  have hdiv : p * c / p = c := Nat.mul_div_cancel_left c hp
  have hcol : ∀ j, ∑ α, cdMatrix s p α j = c := fun j => by
    rw [sum_cdMatrix_apply_of_dvd s hp (dvd_mul_right p c), hdiv]
  have hQ : ∀ j, ∑ α, (cdMatrix s p α j : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := fun j => by
    have h := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun α => (cdMatrix s p α j : ℝ))
      fun _ _ => Nat.cast_nonneg _
    rwa [← Nat.cast_sum, hcol j] at h
  have hDU := distributionUniformity_eq_sum_col s hp (dvd_mul_right p c)
  rw [hdiv] at hDU
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hcp : copyNumber (p * c) p = c := by
    rw [copyNumber, Nat.cast_mul]
    field_simp
  have hnorm : normalized s p = distributionUniformity s p / (p * c) := by
    rw [normalized, Nat.cast_mul]
  have h34 : 3 / 4 * (c : ℝ) * (p * c) = ∑ _j : Fin p, 3 / 4 * (c : ℝ) ^ 2 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hle : ∀ j ∈ (univ : Finset (Fin p)),
      ∑ α, (cdMatrix s p α j : ℝ) ^ 2 - (c : ℝ) ^ 2 / 4 ≤ 3 / 4 * (c : ℝ) ^ 2 :=
    fun j _ => by linarith [hQ j]
  rw [hnorm, hcp]
  constructor
  · rw [div_le_iff₀ (by positivity), hDU, h34]
    exact sum_le_sum hle
  · rw [div_eq_iff (by positivity), hDU, h34, sum_eq_sum_iff_of_le hle]
    refine forall_congr' fun j => ?_
    rw [← sum_sq_eq_sq_sum_iff, hcol j]
    simp only [mem_univ, true_implies]
    constructor
    · intro h
      exact_mod_cast (show (∑ α, (cdMatrix s p α j : ℝ) ^ 2) = (c : ℝ) ^ 2 by linarith)
    · intro h
      have h' : ∑ α, (cdMatrix s p α j : ℝ) ^ 2 = (c : ℝ) ^ 2 := by exact_mod_cast h
      linarith

/-! ### Consensus repeat units, the perfect level and perfect tandem repeats -/

-- Every sequence has a consensus repeat unit at every period.
lemma exists_isConsensus : ∃ d, IsConsensus s p d := by
  have h : ∀ j : Fin p, ∃ α, ∀ β, cdMatrix s p β j ≤ cdMatrix s p α j := fun j => by
    obtain ⟨α, -, hα⟩ := exists_max_image univ (fun α => cdMatrix s p α j) univ_nonempty
    exact ⟨α, fun β => hα β (mem_univ β)⟩
  choose d hd using h
  exact ⟨d, fun j α => hd j α⟩

-- The entries of column `j` off the letter `d j` add up to the number of positions `k` with
-- `k % p = j` and `s k ≠ d j`.
lemma sum_erase_cdMatrix (d : Fin p → Fin 4) (j : Fin p) :
    ∑ α ∈ univ.erase (d j), cdMatrix s p α j = #{k : Fin n | (k : ℕ) % p = j ∧ s k ≠ d j} := by
  simpa using sum_cdMatrix_eq_card_filter_mem s (univ.erase (d j)) j

-- For a consensus repeat unit `d`, the largest entry of column `j` is `f_{d j, j}`.
lemma sup_cdMatrix_eq_of_isConsensus {d : Fin p → Fin 4} (hd : IsConsensus s p d) (j : Fin p) :
    (univ.sup fun α => cdMatrix s p α j) = cdMatrix s p (d j) j :=
  le_antisymm (Finset.sup_le fun α _ => hd j α)
    (le_sup (f := fun α => cdMatrix s p α j) (mem_univ (d j)))

-- For a consensus repeat unit `d`, `PR(p)` is the fraction of the positions `k` that carry the
-- letter `d j` of their column `j = k % p`.
lemma perfectLevel_eq_of_isConsensus (hp : 0 < p) {d : Fin p → Fin 4}
    (hd : IsConsensus s p d) :
    perfectLevel s p = #{k : Fin n | ∃ j : Fin p, (k : ℕ) % p = j ∧ s k = d j} / n := by
  have hcount : ∑ j, cdMatrix s p (d j) j =
      #{k : Fin n | ∃ j : Fin p, (k : ℕ) % p = j ∧ s k = d j} := by
    rw [card_filter_eq_sum_card_filter_mod hp]
    refine sum_congr rfl fun j _ => ?_
    rw [cdMatrix_apply]
    exact congrArg card (filter_congr fun k _ => by grind [Fin.ext_iff])
  rw [perfectLevel]
  simp only [sup_cdMatrix_eq_of_isConsensus s hd, hcount]

-- For `n ≥ 1`, `PR(p) = 1` exactly when every column of the CD matrix has at most one nonzero
-- entry.
lemma perfectLevel_eq_one_iff (hp : 0 < p) (hn : 0 < n) :
    perfectLevel s p = 1 ↔ ∀ j, ∃ α, ∀ β, β ≠ α → cdMatrix s p β j = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hle : ∀ j ∈ (univ : Finset (Fin p)),
      (univ.sup fun α => cdMatrix s p α j) ≤ ∑ α, cdMatrix s p α j :=
    fun j _ => Finset.sup_le fun α _ =>
      single_le_sum (f := fun α => cdMatrix s p α j) (fun _ _ => Nat.zero_le _) (mem_univ α)
  have htot : ∑ j, ∑ α, cdMatrix s p α j = n := by
    rw [sum_comm]
    exact sum_sum_cdMatrix s hp
  rw [perfectLevel, div_eq_one_iff_eq hn', Nat.cast_inj]
  calc (∑ j, univ.sup fun α => cdMatrix s p α j) = n ↔
        (∑ j, univ.sup fun α => cdMatrix s p α j) = ∑ j, ∑ α, cdMatrix s p α j := by
          rw [htot]
    _ ↔ _ := by
      rw [sum_eq_sum_iff_of_le hle]
      simp only [mem_univ, true_implies]
      exact forall_congr' fun j => sup_eq_sum_iff _

-- Every column of the CD matrix has at most one nonzero entry exactly when `s` is a perfect
-- tandem repeat of a unit of length `p`.
lemma forall_concentrated_iff_exists_unit :
    (∀ j, ∃ α, ∀ β, β ≠ α → cdMatrix s p β j = 0) ↔
      ∃ w : Fin p → Fin 4, ∀ (k : Fin n) (j : Fin p), (k : ℕ) % p = j → s k = w j := by
  constructor
  · intro h
    choose w hw using h
    refine ⟨w, fun k j hk => ?_⟩
    by_contra hne
    have h0 := hw j (s k) hne
    rw [cdMatrix_apply, card_eq_zero, filter_eq_empty_iff] at h0
    exact h0 (mem_univ k) ⟨rfl, hk⟩
  · rintro ⟨w, hw⟩ j
    refine ⟨w j, fun β hβ => ?_⟩
    rw [cdMatrix_apply, card_eq_zero, filter_eq_empty_iff]
    rintro k - ⟨rfl, hk⟩
    exact hβ (hw k j hk)

end distributionUniformity

/-- **Properties of the distribution uniformity of congruence-derivative matrices.** Let
`s : Fin n → Fin 4` be a DNA sequence and `p ≥ 1` a period, and let `f_{α,j}` be the entries of
the CD matrix `cdMatrix s p` (see `distributionUniformity` for the definitions and the indexing).

* The `4p` entries sum to `n`, their mean `sampleMean` is `n / (4p)`, and `DU(p)` is `4p` times
  their variance `sampleVar`, the mean of their squared deviations from their mean. So
  `DU(p) ≥ 0`, with `DU(p) = 0` exactly when every entry equals `n / (4p)`.
* A consensus repeat unit exists. For every word `d : Fin p → Fin 4` and column `j`, the entries
  `f_{α,j}` with `α ≠ d j` add up to the number of positions `k` with `k % p = j` and
  `s k ≠ d j`, the mismatches of column `j` against `d`. If `d` is a consensus repeat unit, `PR(p)`
  is the number of positions `k` that carry the letter `d j` of their column `j = k % p`, divided
  by `n`.
* If `p ∣ n`, every column sums to `n / p`. If moreover `n ≥ 1`, then `NDU(p) ≤ (3/4) CP(p)`, and
  the following are equivalent: `NDU(p) = (3/4) CP(p)`; every column is concentrated on a single
  nucleotide, that is, has at most one nonzero entry; `s` is a perfect tandem repeat of a unit
  `w : Fin p → Fin 4`, that is, `s k = w j` whenever `k % p = j`; and `PR(p) = 1`.

Source: C. Yin, "Identification of repeats in DNA sequences using nucleotide distribution
uniformity", arXiv:1608.00567 (2016), Section 2: the text before Definition 2.2, Eqs. (2) and (4)
and the text after Eq. (4), Eq. (8), the discussion of Fig. 1, and Definitions 2.5 and 2.6;
published in J. Theor. Biol. 412 (2017) 138–145, doi:10.1016/j.jtbi.2016.10.013, cited here with
the arXiv version's numbering. The source gives the total and the mean of the entries, introduces
`DU(p)` through their variance, reads the entries off the consensus as mismatches, and defines
`PR(p)` as the fraction of positions that match the consensus. Of the other claims it gives only
special cases: `DU(p) = 0` when every entry equals `n / (4p)`, and, for a perfect tandem repeat,
columns that each hold `n / p` copies of one nucleotide and `NDU(p) = (3/4) CP(p)`. It also
states the range `[0, 3n²/(4p)]` of `DU(p)` for every sequence, which needs `p ∣ n`: for `AAA`
and `p = 2`, `DU(2) = 31/8 > 27/8`. The converses and the equivalence with `PR(p) = 1` are not in
the source. -/
theorem distributionUniformity_spec (s : Fin n → Fin 4) {p : ℕ} (hp : 0 < p) :
    (∑ α, ∑ j, cdMatrix s p α j = n ∧
      sampleMean (fun e : Fin 4 × Fin p => (cdMatrix s p e.1 e.2 : ℝ)) = n / (4 * p) ∧
      distributionUniformity s p =
        4 * p * sampleVar (fun e : Fin 4 × Fin p => (cdMatrix s p e.1 e.2 : ℝ)) ∧
      0 ≤ distributionUniformity s p ∧
      (distributionUniformity s p = 0 ↔ ∀ α j, (cdMatrix s p α j : ℝ) = n / (4 * p))) ∧
    ((∃ d, IsConsensus s p d) ∧
      (∀ (d : Fin p → Fin 4) (j : Fin p),
        ∑ α ∈ univ.erase (d j), cdMatrix s p α j =
          #{k : Fin n | (k : ℕ) % p = j ∧ s k ≠ d j}) ∧
      ∀ d, IsConsensus s p d →
        perfectLevel s p = #{k : Fin n | ∃ j : Fin p, (k : ℕ) % p = j ∧ s k = d j} / n) ∧
    (p ∣ n →
      (∀ j, ∑ α, cdMatrix s p α j = n / p) ∧
      (0 < n →
        normalized s p ≤ 3 / 4 * copyNumber n p ∧
        [normalized s p = 3 / 4 * copyNumber n p,
          ∀ j, ∃ α, ∀ β, β ≠ α → cdMatrix s p β j = 0,
          ∃ w : Fin p → Fin 4, ∀ (k : Fin n) (j : Fin p), (k : ℕ) % p = j → s k = w j,
          perfectLevel s p = 1].TFAE)) := by
  have hsum : ∑ α, ∑ j, (cdMatrix s p α j : ℝ) = n := by
    exact_mod_cast sum_sum_cdMatrix s hp
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hcard : (Fintype.card (Fin 4 × Fin p) : ℝ) = 4 * p := by simp
  have hmean : sampleMean (fun e : Fin 4 × Fin p => (cdMatrix s p e.1 e.2 : ℝ)) = n / (4 * p) := by
    rw [sampleMean_eq_sum_div, Fintype.sum_prod_type, hsum, hcard]
  have hnonneg : ∀ α ∈ (univ : Finset (Fin 4)),
      0 ≤ ∑ j, ((cdMatrix s p α j : ℝ) - n / (4 * p)) ^ 2 :=
    fun α _ => sum_nonneg fun j _ => sq_nonneg _
  refine ⟨⟨sum_sum_cdMatrix s hp, hmean, ?_, sum_nonneg hnonneg, ?_⟩,
    ⟨exists_isConsensus s, sum_erase_cdMatrix s,
      fun d hd => perfectLevel_eq_of_isConsensus s hp hd⟩,
    fun hpn => ⟨sum_cdMatrix_apply_of_dvd s hp hpn, fun hn => ?_⟩⟩
  · rw [sampleVar, hmean, hcard, Fintype.sum_prod_type, distributionUniformity,
      mul_div_cancel₀ _ (by positivity)]
  · rw [distributionUniformity, sum_eq_zero_iff_of_nonneg hnonneg]
    simp only [mem_univ, true_implies]
    refine forall_congr' fun α => ?_
    rw [sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _]
    simp [sub_eq_zero]
  · obtain ⟨hle, heq⟩ := normalized_le_and_eq_iff s hp hpn hn
    refine ⟨hle, ?_⟩
    tfae_have 1 ↔ 2 := heq
    tfae_have 2 ↔ 3 := forall_concentrated_iff_exists_unit s
    tfae_have 4 ↔ 2 := perfectLevel_eq_one_iff s hp hn
    tfae_finish

end Domains.Biology.Omics.NucleotideDistributionUniformity
