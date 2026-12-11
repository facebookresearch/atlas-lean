/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomWalkTailMeasurability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# The cyclic lemma for real partial sums

For real numbers `x₀, …, x_{n-1}`, the `j`-th cyclic shift is `x_j, …, x_{n-1}, x₀, …, x_{j-1}`,
and `k ∈ {1, …, n}` is a strict ascending ladder index of a sequence of partial sums
`s₀ = 0, s₁, …, s_n` when `s_k > s_i` for every `i < k`. If the total `s_n` is positive, then:

* the shift by the last index `j*` at which `s₀, …, s_{n-1}` attain their minimum has all its
  partial sums `s₁^{(j*)}, …, s_n^{(j*)}` positive;
* (Feller's combinatorial lemma) if `r` is the number of shifts for which `n` is a strict
  ascending ladder index, then `r ≥ 1`, and each such shift has exactly `r` strict ascending
  ladder indices in `{1, …, n}`.

Averaging over the cyclic shifts gives, for exchangeable real random variables `X₀, …, X_{n-1}`
with partial sums `S_k`, the inequality `P(S₁ > 0, …, S_n > 0) ≥ P(S_n > 0) / n` and the identity
`∑_{r=1}^{n} P(τ_r⁺ = n) / r = P(S_n > 0) / n`, where `τ_r⁺` is the `r`-th strict ascending ladder
epoch.

## Main definitions

* `shiftPartialSum x n j k`: the `k`-th partial sum `s_k^{(j)}` of the `j`-th cyclic shift of
  `x₀, …, x_{n-1}`.
* `IsStrictLadderIndex s k`: `k ≥ 1` and `s_k > s_i` for every `i < k`.
* `IsStrictLadderEpoch s r k`: `k` is the `r`-th strict ascending ladder index of `s`, that is
  `τ_r⁺ = k`.
* `IsExchangeable X n P`: `X₀, …, X_{n-1}` are exchangeable under the measure `P`.

## Main results

* `shiftPartialSum_pos_of_isLastMinimizer`: the shift at the last minimizer has positive partial
  sums.
* `card_strictLadderIndex_eq_card_terminal`: Feller's combinatorial lemma.
* `exchangeable_cyclic_ladder`: the two consequences for exchangeable random variables.
* `cyclic_lemma`: the three results together.

## Implementation notes

Indices start at `0`: the numbers `x_1, …, x_n` of the usual statement are `x 0, …, x (n - 1)` here,
and the `j`-th shift is `m ↦ x ((j + m) % n)`. The last index `j*` at which `s₀, …, s_{n-1}` attain
their minimum is described by its two properties: `s_{j*} ≤ s_k` for every `k < n`, and
`s_{j*} < s_k` for every `k` with `j* < k < n`. The partial sums of all shifts are differences of
the partial sums `T t = ∑_{i < t} x (i % n)` of the periodic extension of `x`, which satisfy
`T (t + n) = T t + s_n`: `s_k^{(j)} = T (j + k) - T j`. In these terms a shift `j` for which `n` is
a strict ascending ladder index is a terminal-maximal residue, and for such a `j` the index `k` is a
strict ascending ladder index of the shift exactly when the shift `j + k` is terminal-maximal, which
gives the count. The probabilities are values of the measure `P` in `ℝ≥0∞`, and `P` need not be a
probability measure. Exchangeability is used only through the invariance of the law of
`(X₀, …, X_{n-1})` under cyclic shifts.

Takács states the identity for independent and identically distributed random variables. The
lemma for the last minimizer, the identity for exchangeable random variables, and the
inequality are derived here.

## References

* L. Takács, *Theory of Random Fluctuations*, manuscript (1973), released by EURANDOM in 2016,
  the version read: Chapter II, §19, Theorem 1 (pp. II-23–II-24) and equation (8) (p. II-26).
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed.,
  Wiley (1971), Chapter XII.
* F. Spitzer, *A combinatorial lemma and its application to probability theory*, Trans. Amer.
  Math. Soc. 82 (1956), 323–339.
-/

namespace MathlibExt.Probability.CyclicLadderLemma

open MeasureTheory Finset
open scoped ENNReal
open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum)

/-- **Partial sums of a cyclic shift.** For a real sequence `x` and `n, j, k ∈ ℕ`,
`shiftPartialSum x n j k = ∑_{m < k} x ((j + m) % n)`. For `j < n` and `k ≤ n` this is the
`k`-th partial sum of the cyclic shift `x_j, …, x_{n-1}, x₀, …, x_{j-1}` of `x₀, …, x_{n-1}`.

Source: introduced here, for the partial sums `s_k^{(ν)}` of the cyclic permutation `c_ν` of
L. Takács, *Theory of Random Fluctuations*, manuscript (1973; EURANDOM release, 2016), Chapter II,
§19, equation (1) (p. II-23), which are defined there for `n` real numbers and
`k = 0, 1, …, n`. -/
def shiftPartialSum (x : ℕ → ℝ) (n j k : ℕ) : ℝ :=
  ∑ m ∈ range k, x ((j + m) % n)

/-- **Strict ascending ladder index.** For a real sequence `s` and `k ∈ ℕ`, `k` is a strict
ascending ladder index of `s` when `k ≥ 1` and `s i < s k` for every `i < k`.

Source: introduced here, for the ladder indices of L. Takács, *Theory of Random Fluctuations*,
manuscript (1973; EURANDOM release, 2016), Chapter II, §19 (p. II-23), which are defined there
for the partial sums `s₀ = 0, s₁, …, s_n` of `n` real numbers. -/
def IsStrictLadderIndex (s : ℕ → ℝ) (k : ℕ) : Prop :=
  0 < k ∧ ∀ i < k, s i < s k

open scoped Classical in
/-- **Strict ascending ladder epoch.** For a real sequence `s` and `r, k ∈ ℕ`, `k` is the
`r`-th strict ascending ladder epoch of `s` when `k` is a strict ascending ladder index of `s`
and `s` has exactly `r` strict ascending ladder indices in `{1, …, k}`.

Source: introduced here, for the `r`-th ladder index of L. Takács, *Theory of Random
Fluctuations*, manuscript (1973; EURANDOM release, 2016), Chapter II, §19 (p. II-26), which is
defined there for the partial sums of independent and identically distributed real random
variables. -/
def IsStrictLadderEpoch (s : ℕ → ℝ) (r k : ℕ) : Prop :=
  IsStrictLadderIndex s k ∧ ((Icc 1 k).filter (IsStrictLadderIndex s)).card = r

/-- **Exchangeable random variables.** For real functions `X₀, X₁, …` on a measurable space `Ω`,
`n ∈ ℕ` and a measure `P` on `Ω`, `X₀, …, X_{n-1}` are exchangeable under `P` when, for every
permutation `σ` of `{0, …, n - 1}`, the map `ω ↦ (X_{σ 0} ω, …, X_{σ (n - 1)} ω)` has the same
image measure under `P` as `ω ↦ (X₀ ω, …, X_{n-1} ω)`. If `P = 0`, the image measure is zero. If
`P ≠ 0` and the vector map is not `P`-almost everywhere measurable, its image measure is an
arbitrary Dirac probability measure.

Source: introduced here, for the interchangeable real random variables of L. Takács, *Theory of
Random Fluctuations*, manuscript (1973; EURANDOM release, 2016), Chapter III, §22, Theorem 1
(p. III-1), which are random variables on a probability space. -/
def IsExchangeable {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (n : ℕ) (P : Measure Ω) :
    Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    P.map (fun ω (i : Fin n) => X (σ i) ω) = P.map (fun ω (i : Fin n) => X i ω)

/-! ### The periodic extension -/

/-- The partial sums of the periodic extension of `x₀, …, x_{n-1}`. -/
private def perSum (x : ℕ → ℝ) (n t : ℕ) : ℝ :=
  ∑ i ∈ range t, x (i % n)

private theorem shiftPartialSum_eq (x : ℕ → ℝ) (n j k : ℕ) :
    shiftPartialSum x n j k = perSum x n (j + k) - perSum x n j := by
  rw [perSum, perSum, sum_range_add, shiftPartialSum]
  ring

private theorem perSum_add (x : ℕ → ℝ) (n t : ℕ) :
    perSum x n (t + n) = perSum x n t + perSum x n n := by
  rw [perSum, perSum, perSum, add_comm t n, sum_range_add, add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [Nat.add_mod_left]

private theorem shiftPartialSum_zero (x : ℕ → ℝ) (n k : ℕ) :
    shiftPartialSum x n 0 k = perSum x n k := by
  simp only [shiftPartialSum, perSum, zero_add]

private theorem shiftPartialSum_mod (x : ℕ → ℝ) (n j : ℕ) :
    shiftPartialSum x n (j % n) = shiftPartialSum x n j := by
  funext k
  exact sum_congr rfl fun m _ => by rw [Nat.mod_add_mod]

/-- `k` is a strict ascending ladder index of the `j`-th shift, in terms of `perSum`. -/
private theorem isStrictLadderIndex_shift_iff (x : ℕ → ℝ) (n j k : ℕ) :
    IsStrictLadderIndex (shiftPartialSum x n j) k ↔
      0 < k ∧ ∀ i < k, perSum x n (j + i) < perSum x n (j + k) := by
  simp only [IsStrictLadderIndex, shiftPartialSum_eq]
  refine and_congr_right fun _ => forall₂_congr fun i _ => ?_
  constructor <;> intro h <;> linarith

/-- For a terminal-maximal shift `j`, `k ∈ {1, …, n}` is a strict ascending ladder index of the
shift `j` exactly when the shift `j + k` is terminal-maximal. -/
private theorem ladder_iff_terminal (x : ℕ → ℝ) {n j : ℕ}
    (hj : ∀ i < n, perSum x n (j + i) < perSum x n (j + n)) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) :
    (∀ i < k, perSum x n (j + i) < perSum x n (j + k)) ↔
      ∀ i < n, perSum x n (j + k + i) < perSum x n (j + k + n) := by
  have hper := perSum_add x n
  constructor
  · intro h i hi
    have hjk : perSum x n (j + k + n) = perSum x n (j + k) + perSum x n n := hper (j + k)
    by_cases hki : k + i ≤ n
    · have hle : perSum x n (j + k + i) ≤ perSum x n (j + n) := by
        rcases Nat.lt_or_ge (k + i) n with hlt | hge
        · have := hj (k + i) hlt
          rw [← add_assoc] at this
          exact this.le
        · have : j + k + i = j + n := by omega
          rw [this]
      have h0 := h 0 (by omega)
      rw [add_zero] at h0
      have hjn : perSum x n (j + n) = perSum x n j + perSum x n n := hper j
      linarith
    · have hi' := h (k + i - n) (by omega)
      have heq : j + k + i = (j + (k + i - n)) + n := by omega
      rw [heq, hper, hjk]
      linarith
  · intro h i hi
    have h' := h (n - k + i) (by omega)
    have heq : j + k + (n - k + i) = (j + i) + n := by omega
    rw [heq, hper, hper] at h'
    linarith

/-- The shift at the first maximizer of `perSum` over `{0, …, n - 1}` is terminal-maximal. -/
private theorem exists_terminal (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (hpos : 0 < perSum x n n) :
    ∃ j < n, IsStrictLadderIndex (shiftPartialSum x n j) n := by
  have hex : ∃ j, j < n ∧ ∀ m < n, perSum x n m ≤ perSum x n j := by
    obtain ⟨j, hj, hmax⟩ := exists_max_image (range n) (perSum x n) ⟨0, mem_range.mpr hn⟩
    exact ⟨j, mem_range.mp hj, fun m hm => hmax m (mem_range.mpr hm)⟩
  classical
  let j₀ := Nat.find hex
  have hj₀ : j₀ < n ∧ ∀ m < n, perSum x n m ≤ perSum x n j₀ := Nat.find_spec hex
  have hfirst : ∀ m < j₀, perSum x n m < perSum x n j₀ := by
    intro m hm
    have hnot := Nat.find_min hex hm
    push Not at hnot
    obtain ⟨m', hm', hlt⟩ := hnot (by omega)
    exact hlt.trans_le (hj₀.2 m' hm')
  refine ⟨j₀, hj₀.1, (isStrictLadderIndex_shift_iff x n j₀ n).mpr ⟨hn, fun i hi => ?_⟩⟩
  rw [perSum_add]
  by_cases h : j₀ + i < n
  · have := hj₀.2 _ h
    linarith
  · have heq : j₀ + i = (j₀ + i - n) + n := by omega
    rw [heq, perSum_add]
    have := hfirst (j₀ + i - n) (by omega)
    linarith

/-! ### The cyclic lemma -/

/-- **Positive cyclic shift at the last minimizer.** Let `x` be a real sequence and `n ∈ ℕ` with
`s_n = shiftPartialSum x n 0 n > 0`, and let `j < n` be the last index at which
`s₀, …, s_{n-1}` attain their minimum: `s_j ≤ s_k` for every `k < n`, and `s_j < s_k` for every
`k` with `j < k < n`, where `s = shiftPartialSum x n 0`. Then the partial sums of the `j`-th
cyclic shift are positive: `0 < shiftPartialSum x n j k` for every `k ∈ {1, …, n}`.

Source: derived here, for the cyclic permutations of L. Takács, *Theory of Random Fluctuations*,
manuscript (1973; EURANDOM release, 2016), Chapter II, §19 (p. II-23). -/
theorem shiftPartialSum_pos_of_isLastMinimizer (x : ℕ → ℝ) {n : ℕ}
    (hpos : 0 < shiftPartialSum x n 0 n) {j : ℕ} (hj : j < n)
    (hmin : ∀ k < n, shiftPartialSum x n 0 j ≤ shiftPartialSum x n 0 k)
    (hlast : ∀ k, j < k → k < n → shiftPartialSum x n 0 j < shiftPartialSum x n 0 k)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : 0 < shiftPartialSum x n j k := by
  simp only [shiftPartialSum_zero] at hpos hmin hlast
  rw [shiftPartialSum_eq, sub_pos]
  by_cases h : j + k < n
  · exact hlast (j + k) (by omega) h
  · have heq : j + k = (j + k - n) + n := by omega
    rw [heq, perSum_add]
    have := hmin (j + k - n) (by omega)
    linarith

/-- A last minimizer exists. -/
private theorem exists_isLastMinimizer (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ j < n, (∀ k < n, shiftPartialSum x n 0 j ≤ shiftPartialSum x n 0 k) ∧
      ∀ k, j < k → k < n → shiftPartialSum x n 0 j < shiftPartialSum x n 0 k := by
  classical
  obtain ⟨j₁, hj₁, hmin₁⟩ :=
    exists_min_image (range n) (shiftPartialSum x n 0) ⟨0, mem_range.mpr hn⟩
  set A := (range n).filter (fun k => shiftPartialSum x n 0 k = shiftPartialSum x n 0 j₁)
  have hA : A.Nonempty := ⟨j₁, mem_filter.mpr ⟨hj₁, rfl⟩⟩
  have hmem := A.max'_mem hA
  rw [mem_filter, mem_range] at hmem
  refine ⟨A.max' hA, hmem.1, fun k hk => ?_, fun k hk hkn => ?_⟩
  · rw [hmem.2]
    exact hmin₁ k (mem_range.mpr hk)
  · rw [hmem.2]
    refine lt_of_le_of_ne (hmin₁ k (mem_range.mpr hkn)) fun heq => ?_
    have : k ∈ A := mem_filter.mpr ⟨mem_range.mpr hkn, heq.symm⟩
    exact absurd (A.le_max' k this) (by omega)

open scoped Classical in
/-- **Feller's combinatorial lemma.** Let `x` be a real sequence and `n ∈ ℕ` with
`s_n = shiftPartialSum x n 0 n > 0`, and let `r` be the number of `j ∈ {0, …, n - 1}` for which
`n` is a strict ascending ladder index of the partial sums of the `j`-th cyclic shift. Then
`r ≥ 1`, and for every such `j` the partial sums of the `j`-th cyclic shift have exactly `r`
strict ascending ladder indices in `{1, …, n}`.

Source: L. Takács, *Theory of Random Fluctuations*, manuscript (1973; EURANDOM release, 2016),
Chapter II, §19, Theorem 1 (pp. II-23–II-24). -/
theorem card_strictLadderIndex_eq_card_terminal (x : ℕ → ℝ) {n : ℕ}
    (hpos : 0 < shiftPartialSum x n 0 n) :
    1 ≤ ((range n).filter fun j => IsStrictLadderIndex (shiftPartialSum x n j) n).card ∧
      ∀ j < n, IsStrictLadderIndex (shiftPartialSum x n j) n →
        ((Icc 1 n).filter (IsStrictLadderIndex (shiftPartialSum x n j))).card =
          ((range n).filter fun j => IsStrictLadderIndex (shiftPartialSum x n j) n).card := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp [shiftPartialSum] at hpos
    · exact h
  rw [shiftPartialSum_zero] at hpos
  refine ⟨?_, fun j hj hTM => ?_⟩
  · obtain ⟨j, hj, hTM⟩ := exists_terminal x hn hpos
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, hTM⟩⟩
  have hTM' := ((isStrictLadderIndex_shift_iff x n j n).mp hTM).2
  -- terminal-maximality of the shift `ν` depends only on `ν % n`
  have hmod : ∀ ν, IsStrictLadderIndex (shiftPartialSum x n (ν % n)) n ↔
      IsStrictLadderIndex (shiftPartialSum x n ν) n := fun ν => by rw [shiftPartialSum_mod]
  have hkey : ∀ k, 1 ≤ k → k ≤ n → (IsStrictLadderIndex (shiftPartialSum x n j) k ↔
      IsStrictLadderIndex (shiftPartialSum x n (j + k)) n) := by
    intro k hk1 hkn
    rw [isStrictLadderIndex_shift_iff, isStrictLadderIndex_shift_iff]
    have := ladder_iff_terminal x hTM' hk1 hkn
    constructor
    · rintro ⟨-, h⟩
      exact ⟨hn, this.mp h⟩
    · rintro ⟨-, h⟩
      exact ⟨by omega, this.mpr h⟩
  refine card_bij (fun k _ => (j + k) % n) (fun k hk => ?_) (fun k₁ hk₁ k₂ hk₂ heq => ?_)
    (fun ν hν => ?_)
  · rw [mem_filter, mem_Icc] at hk
    rw [mem_filter, mem_range, hmod]
    exact ⟨Nat.mod_lt _ hn, (hkey k hk.1.1 hk.1.2).mp hk.2⟩
  · rw [mem_filter, mem_Icc] at hk₁ hk₂
    rcases le_total k₁ k₂ with h | h
    · have hd : (j + k₂ - (j + k₁)) % n = 0 := Nat.sub_mod_eq_zero_of_mod_eq heq.symm
      have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) (by omega)
      omega
    · have hd : (j + k₁ - (j + k₂)) % n = 0 := Nat.sub_mod_eq_zero_of_mod_eq heq
      have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) (by omega)
      omega
  · rw [mem_filter, mem_range] at hν
    by_cases hjν : j < ν
    · refine ⟨ν - j, ?_, ?_⟩
      · rw [mem_filter, mem_Icc, hkey (ν - j) (by omega) (by omega)]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [show j + (ν - j) = ν by omega]
        exact hν.2
      · show (j + (ν - j)) % n = ν
        rw [show j + (ν - j) = ν by omega, Nat.mod_eq_of_lt hν.1]
    · refine ⟨ν + n - j, ?_, ?_⟩
      · rw [mem_filter, mem_Icc, hkey (ν + n - j) (by omega) (by omega)]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [show j + (ν + n - j) = ν + n by omega, ← hmod, Nat.add_mod_right,
          Nat.mod_eq_of_lt hν.1]
        exact hν.2
      · show (j + (ν + n - j)) % n = ν
        rw [show j + (ν + n - j) = ν + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hν.1]

/-! ### Averaging over the cyclic shifts -/

private theorem isStrictLadderIndex_congr {s s' : ℕ → ℝ} {k : ℕ} (h : ∀ i ≤ k, s i = s' i) :
    IsStrictLadderIndex s k ↔ IsStrictLadderIndex s' k := by
  refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
  rw [h i hi.le, h k le_rfl]

private theorem isStrictLadderEpoch_congr {s s' : ℕ → ℝ} {r k : ℕ} (h : ∀ i ≤ k, s i = s' i) :
    IsStrictLadderEpoch s r k ↔ IsStrictLadderEpoch s' r k := by
  classical
  unfold IsStrictLadderEpoch
  rw [isStrictLadderIndex_congr h]
  refine and_congr_right fun _ => ?_
  rw [filter_congr fun i hi => isStrictLadderIndex_congr fun i' hi' =>
    h i' (hi'.trans (mem_Icc.mp hi).2)]

/-- If `n` is a strict ascending ladder index of a shift, then `s_n > 0`. -/
private theorem pos_of_terminal (x : ℕ → ℝ) {n j : ℕ}
    (h : IsStrictLadderIndex (shiftPartialSum x n j) n) : 0 < shiftPartialSum x n 0 n := by
  have h0 := h.2 0 h.1
  rw [shiftPartialSum_eq, shiftPartialSum_eq, add_zero, sub_self, perSum_add] at h0
  rw [shiftPartialSum_zero]
  linarith

open scoped Classical in
/-- The pointwise identity behind the second consequence. -/
private theorem sum_epoch_indicator (x : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, ∑ r ∈ Icc 1 n,
        (r : ℝ≥0∞)⁻¹ * (if IsStrictLadderEpoch (shiftPartialSum x n j) r n then 1 else 0) =
      if 0 < shiftPartialSum x n 0 n then 1 else 0 := by
  by_cases hpos : 0 < shiftPartialSum x n 0 n
  · rw [ite_eq_left hpos]
    obtain ⟨hR1, hcount⟩ := card_strictLadderIndex_eq_card_terminal x hpos
    set R := ((range n).filter fun j => IsStrictLadderIndex (shiftPartialSum x n j) n).card
      with hR
    have hRn : R ≤ n := (card_filter_le _ _).trans (card_range n).le
    have hinner : ∀ j ∈ range n, ∑ r ∈ Icc 1 n,
        (r : ℝ≥0∞)⁻¹ * (if IsStrictLadderEpoch (shiftPartialSum x n j) r n then 1 else 0) =
          if IsStrictLadderIndex (shiftPartialSum x n j) n then (R : ℝ≥0∞)⁻¹ else 0 := by
      intro j hj
      by_cases hTM : IsStrictLadderIndex (shiftPartialSum x n j) n
      · have hc := hcount j (mem_range.mp hj) hTM
        rw [ite_eq_left hTM]
        have : ∀ r ∈ Icc 1 n, (r : ℝ≥0∞)⁻¹ *
            (if IsStrictLadderEpoch (shiftPartialSum x n j) r n then 1 else 0) =
              if r = R then (r : ℝ≥0∞)⁻¹ else 0 := by
          intro r _
          unfold IsStrictLadderEpoch
          rw [hc]
          by_cases hr : r = R
          · rw [ite_eq_left ⟨hTM, hr.symm⟩, ite_eq_left hr, mul_one]
          · rw [ite_eq_right (fun h => hr h.2.symm), ite_eq_right hr, mul_zero]
        rw [sum_congr rfl this, sum_ite_eq', ite_eq_left (mem_Icc.mpr ⟨hR1, hRn⟩)]
      · rw [ite_eq_right hTM]
        refine sum_eq_zero fun r _ => ?_
        rw [ite_eq_right (fun h => hTM h.1), mul_zero]
    rw [sum_congr rfl hinner, sum_ite, sum_const_zero, add_zero, sum_const, ← hR,
      nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast (show R ≠ 0 by omega))
      (ENNReal.natCast_ne_top R)
  · rw [ite_eq_right hpos]
    refine sum_eq_zero fun j _ => sum_eq_zero fun r _ => ?_
    rw [ite_eq_right (fun h => hpos (pos_of_terminal x h.1)), mul_zero]

open scoped Classical in
/-- The pointwise inequality behind the first consequence. -/
private theorem le_sum_pos_indicator (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    (if 0 < shiftPartialSum x n 0 n then 1 else 0 : ℝ≥0∞) ≤
      ∑ j ∈ range n, if ∀ k ∈ Icc 1 n, 0 < shiftPartialSum x n j k then 1 else 0 := by
  by_cases hpos : 0 < shiftPartialSum x n 0 n
  · rw [ite_eq_left hpos]
    obtain ⟨j, hj, hmin, hlast⟩ := exists_isLastMinimizer x hn
    have hall : ∀ k ∈ Icc 1 n, 0 < shiftPartialSum x n j k := fun k hk =>
      shiftPartialSum_pos_of_isLastMinimizer x hpos hj hmin hlast (mem_Icc.mp hk).1
        (mem_Icc.mp hk).2
    calc (1 : ℝ≥0∞) = if ∀ k ∈ Icc 1 n, 0 < shiftPartialSum x n j k then 1 else 0 :=
          (ite_eq_left hall).symm
      _ ≤ _ := single_le_sum (f := fun j =>
          if ∀ k ∈ Icc 1 n, 0 < shiftPartialSum x n j k then (1 : ℝ≥0∞) else 0)
          (fun _ _ => zero_le) (mem_range.mpr hj)
  · rw [ite_eq_right hpos]
    exact zero_le

/-! ### Exchangeable random variables -/

section Exchangeable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The partial sums of a vector `y ∈ ℝ^n`, as a sequence. -/
private def vecSum {n : ℕ} (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ range k, if h : m < n then y ⟨m, h⟩ else 0

private theorem measurable_vecSum (n k : ℕ) : Measurable fun y : Fin n → ℝ => vecSum y k := by
  refine Finset.measurable_sum _ fun m _ => ?_
  by_cases h : m < n
  · simp only [h, dite_true]
    exact measurable_pi_apply _
  · simp only [h, dite_false]
    exact measurable_const

private theorem measurable_isStrictLadderIndex (n k : ℕ) :
    Measurable fun y : Fin n → ℝ => IsStrictLadderIndex (vecSum y) k := by
  refine Measurable.and measurable_const (Measurable.forall fun i =>
    Measurable.imp measurable_const ?_)
  exact measurableSet_setOfPred.mp
    (measurableSet_lt (measurable_vecSum n i) (measurable_vecSum n k))

open scoped Classical in
private theorem measurableSet_isStrictLadderEpoch (n r k : ℕ) :
    MeasurableSet {y : Fin n → ℝ | IsStrictLadderEpoch (vecSum y) r k} := by
  have hcard : Measurable fun y : Fin n → ℝ =>
      ((Icc 1 k).filter (IsStrictLadderIndex (vecSum y))).card := by
    simp_rw [card_filter]
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_setOfPred.mpr (measurable_isStrictLadderIndex n i)
  have hset : {y : Fin n → ℝ | IsStrictLadderEpoch (vecSum y) r k} =
      {y | IsStrictLadderIndex (vecSum y) k} ∩
        (fun y : Fin n → ℝ => ((Icc 1 k).filter (IsStrictLadderIndex (vecSum y))).card) ⁻¹' {r} :=
    rfl
  rw [hset]
  exact (measurableSet_setOfPred.mpr (measurable_isStrictLadderIndex n k)).inter
    (hcard (measurableSet_singleton r))

private theorem measurableSet_pos (n k : ℕ) :
    MeasurableSet {y : Fin n → ℝ | 0 < vecSum y k} :=
  measurableSet_lt measurable_const (measurable_vecSum n k)

private theorem measurableSet_allPos (n : ℕ) :
    MeasurableSet {y : Fin n → ℝ | ∀ k ∈ Icc 1 n, 0 < vecSum y k} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_pos n k

/-- The vector `(X_j, …, X_{n-1}, X₀, …, X_{j-1})` at `ω`. -/
private def shiftVec (X : ℕ → Ω → ℝ) (n j : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun i => X ((j + i) % n) ω

private theorem measurable_shiftVec {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (n j : ℕ) :
    Measurable (shiftVec X n j) :=
  measurable_pi_iff.mpr fun _ => hX _

omit [MeasurableSpace Ω] in
private theorem vecSum_shiftVec (X : ℕ → Ω → ℝ) (n j : ℕ) (ω : Ω) {k : ℕ} (hk : k ≤ n) :
    vecSum (shiftVec X n j ω) k = shiftPartialSum (fun i => X i ω) n j k := by
  refine sum_congr rfl fun m hm => ?_
  rw [dite_eq_left ((mem_range.mp hm).trans_le hk)]
  rfl

omit [MeasurableSpace Ω] in
private theorem shiftPartialSum_zero_eq (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) {k : ℕ} (hk : k ≤ n) :
    shiftPartialSum (fun i => X i ω) n 0 k = randomWalkPartialSum X k ω := by
  refine sum_congr rfl fun m hm => ?_
  rw [zero_add, Nat.mod_eq_of_lt ((mem_range.mp hm).trans_le hk)]

/-- Exchangeability makes the law of every cyclic shift of `(X₀, …, X_{n-1})` that of the
vector itself. -/
private theorem measure_shiftVec_preimage {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    {n : ℕ} (hn : 0 < n) {P : Measure Ω} (hP : IsExchangeable X n P) (j : ℕ)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    P (shiftVec X n j ⁻¹' A) = P (shiftVec X n 0 ⁻¹' A) := by
  have : NeZero n := ⟨hn.ne'⟩
  let a : Fin n := ⟨j % n, Nat.mod_lt j hn⟩
  have hj : shiftVec X n j = fun ω (i : Fin n) => X ((Equiv.addLeft a i : Fin n) : ℕ) ω := by
    funext ω i
    simp only [shiftVec, Equiv.coe_addLeft, Fin.val_add, a, Nat.mod_add_mod]
  have h0 : shiftVec X n 0 = fun ω (i : Fin n) => X i ω := by
    funext ω i
    simp only [shiftVec, zero_add, Nat.mod_eq_of_lt i.isLt]
  rw [← Measure.map_apply (measurable_shiftVec hX n j) hA,
    ← Measure.map_apply (measurable_shiftVec hX n 0) hA, hj, h0, hP]

/-- **The cyclic lemma for exchangeable random variables.** Let `X₀, X₁, …` be measurable real
functions on a measurable space `Ω`, `n ≥ 1`, and `P` a measure on `Ω` under which
`X₀, …, X_{n-1}` are exchangeable, and write `S_k` for the partial sums
`randomWalkPartialSum X k`. Then
`P(S_n > 0) / n ≤ P(S₁ > 0, …, S_n > 0)`, and
`∑_{r=1}^{n} P(τ_r⁺ = n) / r = P(S_n > 0) / n`, where `τ_r⁺ = n` means that `n` is the `r`-th
strict ascending ladder epoch of `S`.

Source: L. Takács, *Theory of Random Fluctuations*, manuscript (1973; EURANDOM release, 2016),
Chapter II, §19, equation (8) (p. II-26), which is stated there for independent and identically
distributed real random variables. Derived here for exchangeable random variables, and the
inequality. -/
theorem exchangeable_cyclic_ladder {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) {n : ℕ}
    (hn : 0 < n) {P : Measure Ω} (hP : IsExchangeable X n P) :
    (n : ℝ≥0∞)⁻¹ * P {ω | 0 < randomWalkPartialSum X n ω} ≤
        P {ω | ∀ k ∈ Icc 1 n, 0 < randomWalkPartialSum X k ω} ∧
      ∑ r ∈ Icc 1 n, (r : ℝ≥0∞)⁻¹ *
          P {ω | IsStrictLadderEpoch (fun k => randomWalkPartialSum X k ω) r n} =
        (n : ℝ≥0∞)⁻¹ * P {ω | 0 < randomWalkPartialSum X n ω} := by
  classical
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  -- the events, as preimages under the shifted vectors
  set B : Set (Fin n → ℝ) := {y | 0 < vecSum y n} with hB_def
  set C : Set (Fin n → ℝ) := {y | ∀ k ∈ Icc 1 n, 0 < vecSum y k} with hC_def
  set E : ℕ → Set (Fin n → ℝ) := fun r => {y | IsStrictLadderEpoch (vecSum y) r n} with hE_def
  have hBm : MeasurableSet B := measurableSet_pos n n
  have hCm : MeasurableSet C := measurableSet_allPos n
  have hEm : ∀ r, MeasurableSet (E r) := fun r => measurableSet_isStrictLadderEpoch n r n
  have hvm : ∀ j, Measurable (shiftVec X n j) := measurable_shiftVec hX n
  have hBω : ∀ j ω, shiftVec X n j ω ∈ B ↔ 0 < shiftPartialSum (fun i => X i ω) n j n := by
    intro j ω
    rw [hB_def, Set.mem_ofPred_eq, vecSum_shiftVec X n j ω le_rfl]
  have hB0 : ∀ ω, shiftVec X n 0 ω ∈ B ↔ 0 < randomWalkPartialSum X n ω := by
    intro ω
    rw [hBω, shiftPartialSum_zero_eq X n ω le_rfl]
  have hCω : ∀ j ω, shiftVec X n j ω ∈ C ↔ ∀ k ∈ Icc 1 n,
      0 < shiftPartialSum (fun i => X i ω) n j k := by
    intro j ω
    rw [hC_def, Set.mem_ofPred_eq]
    exact forall₂_congr fun k hk => by rw [vecSum_shiftVec X n j ω (mem_Icc.mp hk).2]
  have hEω : ∀ j r ω, shiftVec X n j ω ∈ E r ↔
      IsStrictLadderEpoch (shiftPartialSum (fun i => X i ω) n j) r n := by
    intro j r ω
    rw [hE_def, Set.mem_ofPred_eq]
    exact isStrictLadderEpoch_congr fun i hi => vecSum_shiftVec X n j ω hi
  have hsetB : {ω | 0 < randomWalkPartialSum X n ω} = shiftVec X n 0 ⁻¹' B := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_preimage, hB0]
  have hsetC : {ω | ∀ k ∈ Icc 1 n, 0 < randomWalkPartialSum X k ω} = shiftVec X n 0 ⁻¹' C := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_preimage, hCω]
    exact forall₂_congr fun k hk => by rw [shiftPartialSum_zero_eq X n ω (mem_Icc.mp hk).2]
  have hsetE : ∀ r, {ω | IsStrictLadderEpoch (fun k => randomWalkPartialSum X k ω) r n} =
      shiftVec X n 0 ⁻¹' E r := by
    intro r
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_preimage, hEω]
    exact isStrictLadderEpoch_congr fun i hi => (shiftPartialSum_zero_eq X n ω hi).symm
  rw [hsetB, hsetC]
  simp_rw [hsetE]
  -- the measure of `B` as an integral
  have hBint : P (shiftVec X n 0 ⁻¹' B) =
      ∫⁻ ω, (shiftVec X n 0 ⁻¹' B).indicator 1 ω ∂P :=
    (lintegral_indicator_one (hvm 0 hBm)).symm
  constructor
  · -- the first consequence
    have hsum : P (shiftVec X n 0 ⁻¹' B) ≤ ∑ j ∈ range n, P (shiftVec X n j ⁻¹' C) := by
      rw [hBint]
      have : ∀ j ∈ range n, P (shiftVec X n j ⁻¹' C) =
          ∫⁻ ω, (shiftVec X n j ⁻¹' C).indicator 1 ω ∂P :=
        fun j _ => (lintegral_indicator_one (hvm j hCm)).symm
      rw [sum_congr rfl this, ← lintegral_finsetSum _ fun j _ =>
        measurable_one.indicator (hvm j hCm)]
      refine lintegral_mono fun ω => ?_
      have hle := le_sum_pos_indicator (fun i => X i ω) hn
      simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply, hBω, hCω]
      convert hle
    have heq : ∀ j ∈ range n, P (shiftVec X n j ⁻¹' C) = P (shiftVec X n 0 ⁻¹' C) :=
      fun j _ => measure_shiftVec_preimage hX hn hP j hCm
    rw [sum_congr rfl heq, sum_const, card_range, nsmul_eq_mul] at hsum
    calc (n : ℝ≥0∞)⁻¹ * P (shiftVec X n 0 ⁻¹' B)
        ≤ (n : ℝ≥0∞)⁻¹ * (n * P (shiftVec X n 0 ⁻¹' C)) := by gcongr
      _ = P (shiftVec X n 0 ⁻¹' C) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hn0 hntop, one_mul]
  · -- the second consequence
    have hsum : ∑ j ∈ range n, ∑ r ∈ Icc 1 n, (r : ℝ≥0∞)⁻¹ * P (shiftVec X n j ⁻¹' E r) =
        P (shiftVec X n 0 ⁻¹' B) := by
      rw [hBint]
      have : ∀ j ∈ range n, ∑ r ∈ Icc 1 n, (r : ℝ≥0∞)⁻¹ * P (shiftVec X n j ⁻¹' E r) =
          ∫⁻ ω, ∑ r ∈ Icc 1 n, (r : ℝ≥0∞)⁻¹ * (shiftVec X n j ⁻¹' E r).indicator 1 ω ∂P := by
        intro j _
        rw [lintegral_finsetSum _ fun r _ =>
          (measurable_one.indicator (hvm j (hEm r))).const_mul _]
        refine sum_congr rfl fun r _ => ?_
        rw [lintegral_const_mul _ (measurable_one.indicator (hvm j (hEm r))),
          lintegral_indicator_one (hvm j (hEm r))]
      rw [sum_congr rfl this, ← lintegral_finsetSum _ fun j _ =>
        Finset.measurable_sum _ fun r _ =>
          (measurable_one.indicator (hvm j (hEm r))).const_mul _]
      refine lintegral_congr fun ω => ?_
      have hid := sum_epoch_indicator (fun i => X i ω) n
      simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply, hEω, hBω]
      convert hid
    have heq : ∀ j ∈ range n, ∑ r ∈ Icc 1 n, (r : ℝ≥0∞)⁻¹ * P (shiftVec X n j ⁻¹' E r) =
        ∑ r ∈ Icc 1 n, (r : ℝ≥0∞)⁻¹ * P (shiftVec X n 0 ⁻¹' E r) := fun j _ =>
      sum_congr rfl fun r _ => by rw [measure_shiftVec_preimage hX hn hP j (hEm r)]
    rw [sum_congr rfl heq, sum_const, card_range, nsmul_eq_mul] at hsum
    rw [← hsum, ← mul_assoc, ENNReal.inv_mul_cancel hn0 hntop, one_mul]

end Exchangeable

/-! ### The page -/

open scoped Classical in
/-- **Cyclic lemma for real partial sums.** Let `x` be a real sequence and `n ≥ 1` with
`s_n > 0`, where `s_k^{(j)} = shiftPartialSum x n j k` is the `k`-th partial sum of the `j`-th
cyclic shift of `x₀, …, x_{n-1}` and `s = s^{(0)}`.
1. There is a last index `j* < n` at which `s₀, …, s_{n-1}` attain their minimum (`s_{j*} ≤ s_k`
   for every `k < n`, and `s_{j*} < s_k` for every `k` with `j* < k < n`), and for every such
   `j*`, `s_k^{(j*)} > 0` for every `k ∈ {1, …, n}`.
2. If `r` is the number of `j ∈ {0, …, n - 1}` for which `n` is a strict ascending ladder index of
   `s^{(j)}`, then `r ≥ 1`, and each such `s^{(j)}` has exactly `r` strict ascending ladder
   indices in `{1, …, n}`.
3. For measurable real functions `X₀, X₁, …` on a measurable space, exchangeable under a measure
   `P`, with partial sums `S_k = randomWalkPartialSum X k`,
   `P(S_n > 0) / n ≤ P(S₁ > 0, …, S_n > 0)` and `∑_{r=1}^{n} P(τ_r⁺ = n) / r = P(S_n > 0) / n`,
   where `τ_r⁺ = n` means that `n` is the `r`-th strict ascending ladder epoch of `S`.

Source: L. Takács, *Theory of Random Fluctuations*, manuscript (1973; EURANDOM release, 2016),
Chapter II, §19: Theorem 1 (pp. II-23–II-24) for item 2, and equation (8) (p. II-26) for the
identity of item 3, which is stated there for independent and identically distributed real
random variables. Derived here: item 1, the identity of item 3 for exchangeable random
variables, and the inequality of item 3. -/
theorem cyclic_lemma (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (hpos : 0 < shiftPartialSum x n 0 n) :
    ((∃ j < n, (∀ k < n, shiftPartialSum x n 0 j ≤ shiftPartialSum x n 0 k) ∧
        ∀ k, j < k → k < n → shiftPartialSum x n 0 j < shiftPartialSum x n 0 k) ∧
      ∀ j < n, (∀ k < n, shiftPartialSum x n 0 j ≤ shiftPartialSum x n 0 k) →
        (∀ k, j < k → k < n → shiftPartialSum x n 0 j < shiftPartialSum x n 0 k) →
        ∀ k ∈ Icc 1 n, 0 < shiftPartialSum x n j k) ∧
    (1 ≤ ((range n).filter fun j => IsStrictLadderIndex (shiftPartialSum x n j) n).card ∧
      ∀ j < n, IsStrictLadderIndex (shiftPartialSum x n j) n →
        ((Icc 1 n).filter (IsStrictLadderIndex (shiftPartialSum x n j))).card =
          ((range n).filter fun j => IsStrictLadderIndex (shiftPartialSum x n j) n).card) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω},
      (∀ i, Measurable (X i)) → IsExchangeable X n P →
      (n : ℝ≥0∞)⁻¹ * P {ω | 0 < randomWalkPartialSum X n ω} ≤
          P {ω | ∀ k ∈ Icc 1 n, 0 < randomWalkPartialSum X k ω} ∧
        ∑ r ∈ Icc 1 n, (r : ℝ≥0∞)⁻¹ *
            P {ω | IsStrictLadderEpoch (fun k => randomWalkPartialSum X k ω) r n} =
          (n : ℝ≥0∞)⁻¹ * P {ω | 0 < randomWalkPartialSum X n ω} :=
  ⟨⟨exists_isLastMinimizer x hn, fun _ hj hmin hlast _ hk =>
      shiftPartialSum_pos_of_isLastMinimizer x hpos hj hmin hlast (mem_Icc.mp hk).1
        (mem_Icc.mp hk).2⟩,
    card_strictLadderIndex_eq_card_terminal x hpos,
    fun hX hP => exchangeable_cyclic_ladder hX hn hP⟩

end MathlibExt.Probability.CyclicLadderLemma
