/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Foundations for algorithms in economics and computation: descriptions, counting, and means

Standalone teaching example. It proves the facts about input size and about finite averages that
an algorithms course uses before any algorithm, with every degenerate case included.

Clause map:
- D1, run descriptions. `describe b k`, a bit followed by the self-delimited binary numeral of
  `2 ^ k`, stands for the run of `2 ^ k` copies of `b`: `framed_length` (`2k + 3` bits),
  `describe_vs_run` (`2k + 4` bits against `2 ^ k`, and the unary numeral of `2 ^ k`),
  `decode_eight`, `both_directions` (a description can be longer or shorter than its run),
  `empty_two_descriptions` (descriptions are not unique).
- D2, counting descriptions. `ShortWord m` is the type of binary words shorter than `m`:
  `sum_range_two_pow`, `card_shortWord`, `card_describable_le` (at most `2 ^ m - 1` objects have a
  description, for every decoder, partial or not), `incompressible` (some word of length `L` has
  no shorter description, `L = 0` included), `incompressible_zero`, `few_compress` (fewer than
  `2 ^ (L + 1 - c)` words of length `L` shorten by `c` bits), `few_compress_one` (for `c = 1`
  the count allows all but one word).
- D3, a zero optimum. `ge_mul_zero`: with a zero optimum, every nonnegative output meets
  `ALG ≥ α · OPT`.
- D4, the probabilistic method on a finite law. `exists_pos_mean_le` (some outcome of positive
  probability is at least the mean), `rare_atom` (a mean of `99` with a positive-probability
  outcome `0`), `null_atom_excluded` (an outcome of probability `0` above the mean is not a
  witness), `rare_atom_uniform`.
- D5, a graph word. `triangleWord`, `triangleWord_eq` (the triangle as `11110 111`, eight bits).
-/

@[expose] public section

namespace AtlasTeaching.EconCSFoundations

open MetaMathlibExt.BitstringEncoding

/-! ## D1: run descriptions -/

/-- The description of the run of `2 ^ k` copies of `b`: the bit, then the self-delimited binary
numeral of `2 ^ k`. -/
def describe (b : Bool) (k : ℕ) : List Bool := b :: delimit (Computability.encodeNat (2 ^ k))

/-- The self-delimited binary numeral of `2 ^ k` has `2k + 3` bits. -/
theorem framed_length (k : ℕ) :
    (delimit (Computability.encodeNat (2 ^ k))).length = 2 * k + 3 := by
  rw [length_delimit, MetaMathlibExt.BinaryNatEncoding.length_encodeNat, Nat.size_pow]
  ring

/-- The description of a run of `2 ^ k` bits has `2k + 4` bits; the run itself, and the unary
numeral of `2 ^ k`, have `2 ^ k`. -/
theorem describe_vs_run (b : Bool) (k : ℕ) :
    (describe b k).length = 2 * k + 4 ∧ (List.replicate (2 ^ k) b).length = 2 ^ k ∧
      (Computability.unaryEncodeNat (2 ^ k)).length = 2 ^ k := by
  refine ⟨?_, List.length_replicate, Computability.unary_decode_encode_nat _⟩
  rw [describe, List.length_cons, framed_length]

/-- The count `8` is `0001`, least significant bit first, it decodes back to `8`, and the numeral
of `0` is empty, so its frame is the single bit `0`. -/
theorem decode_eight :
    Computability.encodeNat 8 = [false, false, false, true] ∧
      Computability.decodeNat [false, false, false, true] = 8 ∧
      delimit (Computability.encodeNat 0) = [false] := by
  refine ⟨by decide, by decide, rfl⟩

/-- Expansion preserves length in neither direction: the run of one bit (`k = 0`) has a 4-bit
description, and the run of sixteen bits (`k = 4`) has a 12-bit description. -/
theorem both_directions :
    (describe true 0).length = 4 ∧ (List.replicate (2 ^ 0) true).length = 1 ∧
      (describe true 4).length = 12 ∧ (List.replicate (2 ^ 4) true).length = 16 := by
  decide

/-- The empty word is the run of length `0` of either bit, and the two descriptions differ. -/
theorem empty_two_descriptions :
    List.replicate 0 true = List.replicate 0 false ∧
      (true :: delimit (Computability.encodeNat 0)) ≠
        (false :: delimit (Computability.encodeNat 0)) := by
  decide

/-! ## D2: counting descriptions -/

/-- There are `2 ^ L - 1` binary words of length less than `L`. -/
theorem sum_range_two_pow (L : ℕ) : ∑ j ∈ Finset.range L, 2 ^ j = 2 ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    omega

/-- The binary words of length less than `m`: a length `k < m` and a word of length `k`. -/
abbrev ShortWord (m : ℕ) := Σ k : Fin m, (Fin k.val → Bool)

theorem card_shortWord (m : ℕ) : Fintype.card (ShortWord m) = 2 ^ m - 1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) m]
  exact sum_range_two_pow m

/-- For any decoder that reads words shorter than `m`, and may be undefined on some of them, at
most `2 ^ m - 1` objects have a description. -/
theorem card_describable_le {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ)
    (dec : ShortWord m → Option α) :
    (Finset.univ.filter fun y => ∃ d, dec d = some y).card ≤ 2 ^ m - 1 := by
  calc (Finset.univ.filter fun y => ∃ d, dec d = some y).card
      ≤ (Finset.univ.image dec).card := by
        apply Finset.card_le_card_of_injOn some
        · intro y hy
          obtain ⟨d, hd⟩ := (Finset.mem_filter.1 hy).2
          exact Finset.mem_image.2 ⟨d, Finset.mem_univ _, hd⟩
        · exact Option.some_injective _ |>.injOn
    _ ≤ (Finset.univ : Finset (ShortWord m)).card := Finset.card_image_le
    _ = 2 ^ m - 1 := by rw [Finset.card_univ, card_shortWord]

/-- For every decoder from shorter binary words, partial or not, some word of length `L` has no
shorter description. -/
theorem incompressible (L : ℕ) (dec : ShortWord L → Option (Fin L → Bool)) :
    ∃ y : Fin L → Bool, ∀ d, dec d ≠ some y := by
  by_contra h
  push Not at h
  have hcard := card_describable_le L dec
  have hall : (Finset.univ.filter fun y => ∃ d, dec d = some y) = Finset.univ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact h y
  rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  omega

/-- `L = 0`: there are no shorter words at all, so the empty word has no shorter description. -/
theorem incompressible_zero : IsEmpty (ShortWord 0) ∧
    ∀ dec : ShortWord 0 → Option (Fin 0 → Bool), ∀ d, dec d ≠ some Fin.elim0 :=
  ⟨inferInstance, fun _ d => isEmptyElim d⟩

/-- A description at least `c` bits shorter than `L` has length at most `L - c`, so for every
decoder fewer than `2 ^ (L + 1 - c)` of the `2 ^ L` words of length `L` have one. -/
theorem few_compress (L c : ℕ) (dec : ShortWord (L + 1 - c) → Option (Fin L → Bool)) :
    (Finset.univ.filter fun y => ∃ d, dec d = some y).card ≤ 2 ^ (L + 1 - c) - 1 :=
  card_describable_le (L + 1 - c) dec

/-- For `c = 1` the count allows every word but one: it does not say that most words are
incompressible by one bit. -/
theorem few_compress_one (L : ℕ) (dec : ShortWord L → Option (Fin L → Bool)) :
    (Finset.univ.filter fun y => ∃ d, dec d = some y).card ≤ 2 ^ L - 1 :=
  card_describable_le L dec

/-! ## D3: a zero optimum -/

/-- With a zero optimum, every nonnegative output meets `ALG ≥ α · OPT`, whatever `α`. -/
theorem ge_mul_zero (α alg : ℝ) (h : 0 ≤ alg) : α * 0 ≤ alg := by simpa using h

/-! ## D4: the probabilistic method on a finite law -/

/-- If `p` is a nonnegative weight on a finite type with total `1`, some outcome of positive
weight has value at least the mean `∑ p y * f y`. -/
theorem exists_pos_mean_le {Ω : Type*} [Fintype Ω] (p f : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (h1 : ∑ x, p x = 1) : ∃ x, 0 < p x ∧ ∑ y, p y * f y ≤ f x := by
  by_contra h
  push Not at h
  obtain ⟨x0, hx0⟩ : ∃ x, 0 < p x := by
    by_contra h'
    push Not at h'
    have : ∑ x, p x ≤ 0 := Finset.sum_nonpos fun x _ => h' x
    linarith
  have hlt : ∑ y, p y * f y < ∑ y, p y * ∑ z, p z * f z := by
    apply Finset.sum_lt_sum
    · intro y _
      rcases (hp y).lt_or_eq with hy | hy
      · exact mul_le_mul_of_nonneg_left (h y hy).le (hp y)
      · rw [← hy, zero_mul, zero_mul]
    · exact ⟨x0, Finset.mem_univ _, mul_lt_mul_of_pos_left (h x0 hx0) hx0⟩
  rw [← Finset.sum_mul, h1, one_mul] at hlt
  exact lt_irrefl _ hlt

/-- With probability `1/100` the value `0` and with probability `99/100` the value `100`: the mean
is `99`, the outcome `0` has positive probability, and some outcome of positive probability is at
least `99`. A mean says nothing about the worst outcome of positive probability. -/
theorem rare_atom :
    ∑ y, (![1 / 100, 99 / 100] : Fin 2 → ℝ) y * (![0, 100] : Fin 2 → ℝ) y = 99 ∧
      0 < (![1 / 100, 99 / 100] : Fin 2 → ℝ) 0 ∧ (![0, 100] : Fin 2 → ℝ) 0 = 0 ∧
      ∃ x, 0 < (![1 / 100, 99 / 100] : Fin 2 → ℝ) x ∧ 99 ≤ (![0, 100] : Fin 2 → ℝ) x := by
  have hmean : ∑ y, (![1 / 100, 99 / 100] : Fin 2 → ℝ) y * (![0, 100] : Fin 2 → ℝ) y = 99 := by
    norm_num [Fin.sum_univ_two]
  refine ⟨hmean, by norm_num, rfl, ?_⟩
  obtain ⟨x, hx, hle⟩ := exists_pos_mean_le (![1 / 100, 99 / 100] : Fin 2 → ℝ)
    (![0, 100] : Fin 2 → ℝ) (fun x => by fin_cases x <;> norm_num) (by norm_num [Fin.sum_univ_two])
  exact ⟨x, hx, hmean ▸ hle⟩

/-- Outcomes of probability `0` must be excluded: with weights `0, 1` and values `100, 0`, the
mean is `0` and the outcome `0` lies above it, but the only outcome of positive probability is
`1`, of value `0`. -/
theorem null_atom_excluded :
    ∑ y, (![0, 1] : Fin 2 → ℝ) y * (![100, 0] : Fin 2 → ℝ) y = 0 ∧
      (![100, 0] : Fin 2 → ℝ) 0 > 0 ∧
      ∀ x, 0 < (![0, 1] : Fin 2 → ℝ) x → x = 1 := by
  refine ⟨by norm_num [Fin.sum_univ_two], by norm_num, ?_⟩
  intro x hx
  fin_cases x
  · norm_num at hx
  · rfl

/-- Uniform on `100` outcomes, a value that is `0` on one outcome and `100` on the others sums to
`99 · 100` (mean `99`) and has minimum `0`. -/
theorem rare_atom_uniform :
    (∑ i : Fin 100, (if i = 0 then 0 else 100 : ℕ)) = 99 * 100 ∧
      (if (0 : Fin 100) = 0 then 0 else 100 : ℕ) = 0 := by
  decide +kernel

/-! ## D5: a graph word -/

/-- A word for the triangle with unit weights, in a convention fixed for this example only: the
self-delimited number of vertices, then one adjacency bit per pair `(i, j)` with `i < j`, in
lexicographic order `01, 02, 12`. -/
def triangleWord : List Bool :=
  delimit (Computability.encodeNat 3) ++
    [decide ((⊤ : SimpleGraph (Fin 3)).Adj 0 1), decide ((⊤ : SimpleGraph (Fin 3)).Adj 0 2),
      decide ((⊤ : SimpleGraph (Fin 3)).Adj 1 2)]

/-- The triangle's word is `11110 111`, eight bits. -/
theorem triangleWord_eq :
    triangleWord = [true, true, true, true, false, true, true, true] ∧
      triangleWord.length = 8 := by
  decide

end AtlasTeaching.EconCSFoundations
