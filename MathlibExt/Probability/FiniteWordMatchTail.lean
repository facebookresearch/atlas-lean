/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# A finite tail bound for the longest match of independent words

For fixed starts, agreement through a window of length `m` has probability `p ^ m`.
A union bound over the starts then gives the tail bound. The statement retains the
locator of Arratia and Waterman, *Advances in Mathematics* 55 (1985), Theorem 2,
equation (6).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.SequenceComparisonShared

open MeasureTheory ProbabilityTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- **I.i.d. letters from index 1.** The family `Z` carries letter `i` of the first sequence at
`Sum.inl i` and letter `j` of the second at `Sum.inr j`. The letters indexed from `1`, the family
`fun a => Z (Sum.map Nat.succ Nat.succ a)`, are measurable and independent, and each has the law
of the first letter `Z (Sum.inl 1)`. Nothing is assumed about the letters at index `0`, which no
score reads. -/
structure IIDLetters (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α) : Prop where
  /-- Every letter from index `1` is measurable. -/
  measurable : ∀ a, Measurable (Z (Sum.map Nat.succ Nat.succ a))
  /-- The letters from index `1` are independent. -/
  indep : iIndepFun (fun a => Z (Sum.map Nat.succ Nat.succ a)) P
  /-- Every letter from index `1` has the law of the first letter `Z (Sum.inl 1)`. -/
  identDistrib : ∀ a, IdentDistrib (Z (Sum.map Nat.succ Nat.succ a)) (Z (Sum.inl 1)) P P

end WantedExt.Biology.ComputationalBiology.SequenceComparisonShared

namespace WantedExt.Biology.ComputationalBiology.LongestMatchShiftsWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared (IIDLetters)

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- The letters `X_{i+1}, …, X_{i+m}` and `Y_{j+1}, …, Y_{j+m}` agree. -/
def MatchAt (X Y : ℕ → α) (i j m : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ m → X (i + k) = Y (j + k)

/-- The **longest exact match with shifts** `M_n`: the largest `m` such that the letters
`X_{i+1}, …, X_{i+m}` and `Y_{j+1}, …, Y_{j+m}` agree for some `i, j` with `i + m ≤ n` and
`j + m ≤ n` (equation (2)). -/
noncomputable def longestMatch (X Y : ℕ → α) (n : ℕ) : ℕ :=
  sSup {m | ∃ i j, i + m ≤ n ∧ j + m ≤ n ∧ MatchAt X Y i j m}

/-- **Match probability.** `p = P(X₁ = Y₁)`: `P.real` of the set of outcomes at which the first
letters agree. When the first letters are measurable and the alphabet is countable with measurable
singletons, that set is an event, and under a probability measure this is its probability, as in
the theorems below (`IIDLetters` makes the letters measurable). Otherwise the set need not be
measurable, and `P.real` of a set that is not measurable is its outer measure, not the probability
of an event. -/
noncomputable def matchProb (P : Measure Ω) (Z : ℕ ⊕ ℕ → Ω → α) : ℝ :=
  P.real {ω | Z (Sum.inl 1) ω = Z (Sum.inr 1) ω}

/-- The longest match with shifts between the first `n` letters of `X` and `Y` at the outcome
`ω`. -/
noncomputable def M (Z : ℕ ⊕ ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℕ :=
  longestMatch (fun i => Z (Sum.inl i) ω) (fun j => Z (Sum.inr j) ω) n

-- Reindex the letters that the model declares independent, starting at index one.
private abbrev positiveLetters (Z : ℕ ⊕ ℕ → Ω → α) (a : ℕ ⊕ ℕ) : Ω → α :=
  Z (Sum.map Nat.succ Nat.succ a)

private def pairEvent (Z : ℕ ⊕ ℕ → Ω → α) (i j : ℕ) : Set Ω :=
  {ω | positiveLetters Z (Sum.inl i) ω = positiveLetters Z (Sum.inr j) ω}

private def wordEvent (Z : ℕ ⊕ ℕ → Ω → α) (i j m : ℕ) : Set Ω :=
  {ω | ∀ k < m, ω ∈ pairEvent Z (i + k) (j + k)}

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private theorem mem_wordEvent_iff {Z : ℕ ⊕ ℕ → Ω → α} {i j m : ℕ} {ω : Ω} :
    ω ∈ wordEvent Z i j m ↔
      MatchAt (fun a => Z (Sum.inl a) ω) (fun a => Z (Sum.inr a) ω) i j m := by
  constructor
  · intro h k hk hkm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact h r (by omega)
  · intro h k hk
    exact h (k + 1) (by omega) (by omega)

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private theorem wordEvent_succ (Z : ℕ ⊕ ℕ → Ω → α) (i j m : ℕ) :
    wordEvent Z i j (m + 1) = wordEvent Z i j m ∩ pairEvent Z (i + m) (j + m) := by
  ext ω
  change (∀ k < m + 1, ω ∈ pairEvent Z (i + k) (j + k)) ↔
    (∀ k < m, ω ∈ pairEvent Z (i + k) (j + k)) ∧ ω ∈ pairEvent Z (i + m) (j + m)
  constructor
  · exact fun h => ⟨fun k hk => h k (by omega), h m (by omega)⟩
  · intro ⟨h, hm⟩ k hk
    by_cases hkm : k = m
    · simpa only [hkm] using hm
    · exact h k (by omega)

section

variable [Countable α] [MeasurableSingletonClass α]

-- Each pair has the product of the same two marginal laws.
private theorem measure_pairEvent (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z) (i j : ℕ) :
    P (pairEvent Z i j) = P (pairEvent Z 0 0) := by
  let pair (a b : ℕ) (ω : Ω) :=
    (positiveLetters Z (Sum.inl a) ω, positiveLetters Z (Sum.inr b) ω)
  let diag : Set (α × α) := {z | z.1 = z.2}
  have hdiag : MeasurableSet diag := (Set.to_countable diag).measurableSet
  have hmeas (a b : ℕ) : Measurable (pair a b) :=
    (hZ.measurable (Sum.inl a)).prodMk (hZ.measurable (Sum.inr b))
  have hlaw (a b : ℕ) : Measure.map (pair a b) P =
      (Measure.map (Z (Sum.inl 1)) P).prod (Measure.map (Z (Sum.inl 1)) P) := by
    have hind := hZ.indep.indepFun (Sum.inl_ne_inr : (Sum.inl a : ℕ ⊕ ℕ) ≠ Sum.inr b)
    calc
      Measure.map (pair a b) P =
          (Measure.map (positiveLetters Z (Sum.inl a)) P).prod
            (Measure.map (positiveLetters Z (Sum.inr b)) P) :=
        hind.map_prod_eq_prod_map_map (hZ.measurable (Sum.inl a)).aemeasurable
          (hZ.measurable (Sum.inr b)).aemeasurable
      _ = _ := by rw [(hZ.identDistrib (Sum.inl a)).map_eq, (hZ.identDistrib (Sum.inr b)).map_eq]
  have hpreimage (a b : ℕ) : pair a b ⁻¹' diag = pairEvent Z a b := rfl
  rw [← hpreimage i j, ← hpreimage 0 0, ← Measure.map_apply (hmeas i j) hdiag,
    ← Measure.map_apply (hmeas 0 0) hdiag, hlaw i j, hlaw 0 0]

-- Only coordinates within this fixed pair of windows need to be independent.
private theorem measure_wordEvent (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z) (i j m : ℕ) :
    P (wordEvent Z i j m) = P (pairEvent Z 0 0) ^ m := by
  induction m with
  | zero => simp [wordEvent]
  | succ m ih =>
    let s := (Finset.range m).biUnion fun k =>
      ({Sum.inl (i + k), Sum.inr (j + k)} : Finset (ℕ ⊕ ℕ))
    let t : Finset (ℕ ⊕ ℕ) := {Sum.inl (i + m), Sum.inr (j + m)}
    have hleft (k : ℕ) (hk : k < m) : Sum.inl (i + k) ∈ s :=
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, by simp⟩
    have hright (k : ℕ) (hk : k < m) : Sum.inr (j + k) ∈ s :=
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, by simp⟩
    have hst : Disjoint s t := by
      refine Finset.disjoint_left.mpr ?_
      intro a ha ht
      obtain ⟨k, hk, ha⟩ := Finset.mem_biUnion.mp ha
      have hkm := Finset.mem_range.mp hk
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp_all
    let A : Set (s → α) :=
      {f | ∀ k (hk : k < m), f ⟨Sum.inl (i + k), hleft k hk⟩ = f ⟨Sum.inr (j + k), hright k hk⟩}
    let B : Set (t → α) :=
      {f | f ⟨Sum.inl (i + m), by simp [t]⟩ = f ⟨Sum.inr (j + m), by simp [t]⟩}
    have hs : (fun ω (a : s) => positiveLetters Z a ω) ⁻¹' A = wordEvent Z i j m := rfl
    have ht : (fun ω (a : t) => positiveLetters Z a ω) ⁻¹' B =
        pairEvent Z (i + m) (j + m) := rfl
    have hind := hZ.indep.indepFun_finset s t hst hZ.measurable
    have hmul := hind.measure_inter_preimage_eq_mul A B
      (Set.to_countable A).measurableSet (Set.to_countable B).measurableSet
    rw [hs, ht] at hmul
    rw [wordEvent_succ, hmul, ih, measure_pairEvent P hZ (i + m) (j + m), pow_succ]

private theorem measureReal_wordEvent (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z) (i j m : ℕ) :
    P.real (wordEvent Z i j m) = matchProb P Z ^ m := by
  change (P (wordEvent Z i j m)).toReal = (P (pairEvent Z 0 0)).toReal ^ m
  rw [measure_wordEvent P hZ, ENNReal.toReal_pow]

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] in
private theorem longestMatch_attains (X Y : ℕ → α) (n : ℕ) :
    ∃ i j, i + longestMatch X Y n ≤ n ∧ j + longestMatch X Y n ≤ n ∧
      MatchAt X Y i j (longestMatch X Y n) := by
  let s : Set ℕ := {m | ∃ i j, i + m ≤ n ∧ j + m ≤ n ∧ MatchAt X Y i j m}
  have hzero : 0 ∈ s := ⟨0, 0, by simp, by simp, fun k hk hk' => by omega⟩
  have hbound : BddAbove s := ⟨n, fun m ⟨i, _, hi, _, _⟩ => by omega⟩
  exact Nat.sSup_mem ⟨0, hzero⟩ hbound

-- The finite union counts at most n² starts; overlapping windows need not be independent.
private theorem measureReal_length_ge (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : ℕ ⊕ ℕ → Ω → α} (hZ : IIDLetters P Z) (n m : ℕ) (hm : 0 < m) :
    P.real {ω | m ≤ M Z n ω} ≤ (n : ℝ) ^ 2 * matchProb P Z ^ m := by
  let E (a : Fin n × Fin n) := wordEvent Z a.1 a.2 m
  have hsub : {ω | m ≤ M Z n ω} ⊆ ⋃ a, E a := by
    intro ω hω
    have hh : ∃ i j, i + M Z n ω ≤ n ∧ j + M Z n ω ≤ n ∧
        MatchAt (fun a => Z (Sum.inl a) ω) (fun a => Z (Sum.inr a) ω) i j (M Z n ω) :=
      longestMatch_attains _ _ n
    obtain ⟨i, j, hi, hj, hmatch⟩ := hh
    change m ≤ M Z n ω at hω
    refine Set.mem_iUnion.mpr ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), ?_⟩
    exact mem_wordEvent_iff.mpr (fun k hk hkm => hmatch k hk (hkm.trans hω))
  calc
    _ ≤ P.real (⋃ a, E a) := measureReal_mono hsub
    _ ≤ ∑ a, P.real (E a) := measureReal_iUnion_fintype_le E
    _ = _ := by simp [E, measureReal_wordEvent P hZ, pow_two]

end

/-- **Tail bound for the longest match** (Arratia and Waterman 1985, Theorem 2 and equation (6)):
for i.i.d. letters `X₁, X₂, …, Y₁, Y₂, …` from a countable alphabet with measurable singletons,
under a probability measure, with `p = P(X₁ = Y₁)` and `0 < p < 1`, for every real `b` and every
`n ≥ 1`, `P(M_n - 2 log_{1/p} n ≥ b) ≤ p ^ b`.

Source: Arratia and Waterman (1985), Theorem 2. -/
theorem prob_longestMatch_sub_ge_le [Countable α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z)
    (hp₀ : 0 < matchProb P Z) (hp₁ : matchProb P Z < 1) (b : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    P.real {ω | b ≤ (M Z n ω : ℝ) - 2 * Real.logb (matchProb P Z)⁻¹ n} ≤ matchProb P Z ^ b := by
  let p := matchProb P Z
  let L := Real.logb p⁻¹ (n : ℝ)
  let T := b + 2 * L
  have hp : 0 < p := hp₀
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : p ^ (-L) = (n : ℝ) := by
    rw [Real.rpow_neg hp.le, ← Real.inv_rpow hp.le]
    exact Real.rpow_logb (by positivity) (ne_of_gt ((one_lt_inv₀ hp).mpr hp₁)) (by linarith)
  have hcancel : (n : ℝ) ^ 2 * p ^ T = p ^ b := by
    calc
      _ = (p ^ (-L) * p ^ (-L)) * p ^ T := by rw [hlog, pow_two]
      _ = p ^ ((-L + -L) + T) := by
        rw [Real.rpow_add hp (-L + -L) T, Real.rpow_add hp (-L) (-L)]
      _ = _ := by
        congr 1
        dsimp [T]
        ring
  change P.real {ω | b ≤ (M Z n ω : ℝ) - 2 * L} ≤ p ^ b
  obtain hT | hT := le_or_gt T 0
  · have hpT : 1 ≤ p ^ T := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp₀ hp₁.le hT
    calc
      _ ≤ 1 := measureReal_le_one
      _ ≤ (n : ℝ) ^ 2 * p ^ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hnR) hpT
      _ = _ := hcancel
  · let m := ⌈T⌉₊
    have hm : 0 < m := by
      by_contra! h
      have hle : T ≤ (m : ℝ) := Nat.le_ceil T
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero] at hle
      exact (not_le.mpr hT) hle
    have hevent : {ω | b ≤ (M Z n ω : ℝ) - 2 * L} = {ω | m ≤ M Z n ω} := by
      ext ω
      exact le_sub_iff_add_le.trans Nat.ceil_le.symm
    rw [hevent]
    by_cases hmn : m ≤ n
    · calc
        _ ≤ (n : ℝ) ^ 2 * p ^ m := measureReal_length_ge P hZ n m hm
        _ ≤ (n : ℝ) ^ 2 * p ^ T := by
          rw [← Real.rpow_natCast p m]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hp₀ hp₁.le (Nat.le_ceil T)) (by positivity)
        _ = _ := hcancel
    · have hempty : {ω | m ≤ M Z n ω} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hω
        obtain ⟨i, _, hi, _, _⟩ :=
          longestMatch_attains (fun a => Z (Sum.inl a) ω) (fun a => Z (Sum.inr a) ω) n
        change i + M Z n ω ≤ n at hi
        change m ≤ M Z n ω at hω
        omega
      rw [hempty, measureReal_empty]
      exact Real.rpow_nonneg hp₀.le _

end WantedExt.Biology.ComputationalBiology.LongestMatchShiftsWanted
