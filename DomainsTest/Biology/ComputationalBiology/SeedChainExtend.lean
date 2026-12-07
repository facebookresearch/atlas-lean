/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SeedChainExtend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Tests for the random-string model of k-mer seed-chain-extend
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.SeedChainExtend

open Domains.Biology.ComputationalBiology.SeedChainExtend
open Cslib.Bioinformatics.Assembly.DeBruijn
open MeasureTheory

/-! ### Anchors and chains -/

/-- The `2`-mer `12` at position `1` of `0123` equals the `2`-mer at position `0` of `125`. -/
example : IsAnchor 2 [0, 1, 2, 3] [1, 2, 5] 1 0 := by decide

/-- The `2`-mers `01` and `12` differ. -/
example : ¬ IsAnchor 2 [0, 1, 2, 3] [1, 2, 5] 0 0 := by decide

/-- A `3`-mer anchor needs all three letters to agree. -/
example : IsAnchor 3 [7, 1, 2, 5] [1, 2, 5] 1 0 ∧ ¬ IsAnchor 3 [1, 2, 6] [1, 2, 5] 0 0 := by
  decide

/-- Positions past the last `k`-mer give no anchor, even in equal strings. -/
example : ¬ IsAnchor 2 [0, 1] [0, 1] 1 1 := by decide

/-- Anchors increasing in both coordinates form a chain; overlapping anchors are allowed. -/
example : IsChain 1 [9, 0, 1, 2] [0, 1, 2] [(1, 0), (2, 1), (3, 2)] ∧
    IsChain 2 [9, 0, 1, 2] [0, 1, 2] [(1, 0), (2, 1)] := by
  decide

/-- Chains increase strictly in each coordinate and consist of anchors. -/
example : ¬ IsChain 1 [0, 0] [0] [(0, 0), (1, 0)] ∧ ¬ IsChain 1 [0] [0, 0] [(0, 0), (0, 1)] ∧
    ¬ IsChain 1 [0, 1] [0, 1] [(0, 1)] := by
  decide

/-- The span `(6 - 1) + (7 - 0)` uses the first and the last anchor. -/
example : span [(1, 0), (4, 2), (6, 7)] = 12 ∧ span [(3, 5)] = 0 ∧ span [] = 0 := by decide

/-- The linear-gap score `3 - (1/2) · 12`. -/
example : score (1 / 2) [(1, 0), (4, 2), (6, 7)] = -3 := by
  rw [score, show span [(1, 0), (4, 2), (6, 7)] = 12 by decide]
  norm_num

/-- The empty chain scores `0`. -/
example (ζ : ℝ) : score ζ [] = 0 := by simp [score, span]

/-- The anchors of `501` and `01` for `k = 1`. -/
theorem anchors_501_01 (a : ℕ × ℕ) (h : IsAnchor 1 [5, 0, 1] [0, 1] a.1 a.2) :
    a = (1, 0) ∨ a = (2, 1) := by
  obtain ⟨h1, h2⟩ := h
  have hi : a.1 < 3 := by
    by_contra hc
    exact h1 (List.getElem?_eq_none (by
      rw [show (kmers 1 [5, 0, 1]).length = 3 by decide]
      omega))
  have hj : a.2 < 2 := by
    by_contra hc
    rw [List.getElem?_eq_none (l := kmers 1 [0, 1]) (by
      rw [show (kmers 1 [0, 1]).length = 2 by decide]
      omega)] at h2
    exact h1 h2
  obtain ⟨i, j⟩ := a
  simp only at hi hj h1 h2
  interval_cases i <;> interval_cases j <;> revert h1 h2 <;> decide

/-- The chain of both anchors of `501` and `01` is optimal for `ζ = 1/10`. -/
example : IsOptimalChain 1 [5, 0, 1] [0, 1] (1 / 10) [(1, 0), (2, 1)] := by
  refine ⟨by decide, fun c hc => ?_⟩
  have hs : score (1 / 10) [(1, 0), (2, 1)] = 9 / 5 := by
    rw [score, show span [(1, 0), (2, 1)] = 2 by decide]
    norm_num
  rw [hs]
  obtain ⟨hA, hC⟩ := hc
  match c, hA, hC with
  | [], _, _ => norm_num [score, span]
  | [a], _, _ => norm_num [score, span]
  | [a, b], hA, hC =>
    have ha := anchors_501_01 a (hA a (by simp))
    have hb := anchors_501_01 b (hA b (by simp))
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hC
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hC
    rw [score, show span [(1, 0), (2, 1)] = 2 by decide]
    norm_num
  | a :: b :: d :: e, hA, hC =>
    have ha := anchors_501_01 a (hA a (by simp))
    have hb := anchors_501_01 b (hA b (by simp))
    have hd := anchors_501_01 d (hA d (by simp))
    simp only [List.isChain_cons_cons] at hC
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;>
      simp at hC

/-- A single anchor of `501` and `01` is not optimal for `ζ = 1/10`. -/
example : ¬ IsOptimalChain 1 [5, 0, 1] [0, 1] (1 / 10) [(1, 0)] := by
  rintro ⟨_, h⟩
  have := h [(1, 0), (2, 1)] (by decide)
  rw [score, score, show span [(1, 0), (2, 1)] = 2 by decide,
    show span [(1, 0)] = 0 by decide] at this
  norm_num at this

/-- A high-scoring list of non-anchors is not an optimal chain. -/
example : ¬ IsOptimalChain 1 [5, 0, 1] [0, 1] (1 / 10) [(0, 0), (1, 1), (2, 2)] := by
  rintro ⟨h, _⟩
  revert h
  decide

/-- The anchors of `0199992` and `012` for `k = 1`. -/
theorem anchors_0199992_012 (a : ℕ × ℕ)
    (h : IsAnchor 1 [0, 1, 9, 9, 9, 9, 2] [0, 1, 2] a.1 a.2) :
    a = (0, 0) ∨ a = (1, 1) ∨ a = (6, 2) := by
  obtain ⟨h1, h2⟩ := h
  have hi : a.1 < 7 := by
    by_contra hc
    exact h1 (List.getElem?_eq_none (by
      rw [show (kmers 1 [0, 1, 9, 9, 9, 9, 2]).length = 7 by decide]
      omega))
  have hj : a.2 < 3 := by
    by_contra hc
    rw [List.getElem?_eq_none (l := kmers 1 [0, 1, 2]) (by
      rw [show (kmers 1 [0, 1, 2]).length = 3 by decide]
      omega)] at h2
    exact h1 h2
  obtain ⟨i, j⟩ := a
  simp only at hi hj h1 h2
  interval_cases i <;> interval_cases j <;> revert h1 h2 <;> decide

/-- The chains of `0199992` and `012` for `k = 1`: the increasing lists of the anchors `(0, 0)`,
`(1, 1)` and `(6, 2)`. -/
theorem chains_0199992_012 (c : List (ℕ × ℕ))
    (hc : IsChain 1 [0, 1, 9, 9, 9, 9, 2] [0, 1, 2] c) :
    c = [] ∨ c = [(0, 0)] ∨ c = [(1, 1)] ∨ c = [(6, 2)] ∨ c = [(0, 0), (1, 1)] ∨
      c = [(0, 0), (6, 2)] ∨ c = [(1, 1), (6, 2)] ∨ c = [(0, 0), (1, 1), (6, 2)] := by
  obtain ⟨hA, hC⟩ := hc
  match c, hA, hC with
  | [], _, _ => simp
  | [a], hA, _ =>
    rcases anchors_0199992_012 a (hA a (by simp)) with rfl | rfl | rfl <;> simp
  | [a, b], hA, hC =>
    have ha := anchors_0199992_012 a (hA a (by simp))
    have hb := anchors_0199992_012 b (hA b (by simp))
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hC
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp at hC ⊢
  | [a, b, d], hA, hC =>
    have ha := anchors_0199992_012 a (hA a (by simp))
    have hb := anchors_0199992_012 b (hA b (by simp))
    have hd := anchors_0199992_012 d (hA d (by simp))
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hC
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hd with rfl | rfl | rfl <;> simp at hC ⊢
  | a :: b :: d :: e :: f, hA, hC =>
    have ha := anchors_0199992_012 a (hA a (by simp))
    have hb := anchors_0199992_012 b (hA b (by simp))
    have hd := anchors_0199992_012 d (hA d (by simp))
    have he := anchors_0199992_012 e (hA e (by simp))
    simp only [List.isChain_cons_cons] at hC
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hd with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;> simp at hC

/-- For `ζ = 1/5` the far anchor `(6, 2)` adds more to `ζ` times the span than to the number of
anchors, so the optimal chain of `0199992` and `012` stops at `(1, 1)`. -/
example : IsOptimalChain 1 [0, 1, 9, 9, 9, 9, 2] [0, 1, 2] (1 / 5) [(0, 0), (1, 1)] := by
  refine ⟨by decide, fun c hc => ?_⟩
  rcases chains_0199992_012 c hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [score, span]

/-- For `ζ = 1/7` the far anchor `(6, 2)` pays for its span, so the optimal chain of `0199992` and
`012` takes all three anchors. -/
example : IsOptimalChain 1 [0, 1, 9, 9, 9, 9, 2] [0, 1, 2] (1 / 7) [(0, 0), (1, 1), (6, 2)] := by
  refine ⟨by decide, fun c hc => ?_⟩
  rcases chains_0199992_012 c hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [score, span]

/-! ### Alignment cells and recoverability -/

/-- The cells of the anchor `(2, 5)` for `k = 3`. -/
example : anchorCells 3 (2, 5) = {(2, 5), (3, 6), (4, 7)} := by decide

/-- The extension rectangle `[3 .. 4] × [2 .. 3]` between `(1, 0)` and `(5, 4)` for `k = 2`;
overlapping anchors leave none. -/
example : gapCells 2 (1, 0) (5, 4) = {(3, 2), (3, 3), (4, 2), (4, 3)} ∧
    gapCells 2 (1, 0) (2, 1) = ∅ := by
  decide

/-- The chain `(1, 0), (5, 4)` aligns its four anchor cells and its four gap cells. -/
example : alignCells 2 [(1, 0), (5, 4)] =
    {(1, 0), (2, 1), (5, 4), (6, 5), (3, 2), (3, 3), (4, 2), (4, 3)} := by
  decide

/-- With `S′` of length `7` copied from position `1`, the chain `(1, 0), (5, 4)` covers six
homologous cells `(1 + t, t)`. -/
example : recoverableCount 2 1 7 [(1, 0), (5, 4)] = 6 := by decide

/-- A spurious anchor `(7, 3)` adds no homologous cell, and its extension rectangles reach only
the homologous cell `(3, 2)` between `(1, 0)` and `(8, 7)`. -/
example : recoverableCount 2 1 9 [(1, 0), (7, 3), (8, 7)] = 5 := by decide

/-- The recoverability `6 / 7`. -/
example : recoverability 2 1 7 [(1, 0), (5, 4)] = 6 / 7 := by
  rw [recoverability, show recoverableCount 2 1 7 [(1, 0), (5, 4)] = 6 by decide]
  norm_num

/-- When the last anchor `(6, 5)` ends at the last letter of `S′`, the chain `(1, 0), (6, 5)`
recovers the whole homologous diagonal of length `7`. -/
example : recoverability 2 1 7 [(1, 0), (6, 5)] = 1 := by
  rw [recoverability, show recoverableCount 2 1 7 [(1, 0), (6, 5)] = 7 by decide]
  norm_num

/-- An empty `S′` has recoverability `0`. -/
example : recoverability 2 1 0 [(1, 0)] = 0 := by simp [recoverability]

/-! ### Costs and anchor counts -/

/-- The extension cost `(6 - 3)(4 - 2) + (12 - 8)(9 - 6)` for `k = 2`. -/
example : extensionCost 2 [(1, 0), (6, 4), (12, 9)] = 18 := by decide

/-- The anchors of `01011` and `101` for `k = 2` are `(1, 0)`, `(0, 1)` and `(2, 1)`; for the
offset `p = 1` two are homologous, for `p = 0` none is. -/
example : numAnchors 2 [0, 1, 0, 1, 1] [1, 0, 1] = 3 ∧
    numHomologous 2 1 [0, 1, 0, 1, 1] [1, 0, 1] = 2 ∧
    numSpurious 2 1 [0, 1, 0, 1, 1] [1, 0, 1] = 1 ∧
    numHomologous 2 0 [0, 1, 0, 1, 1] [1, 0, 1] = 0 ∧
    numSpurious 2 0 [0, 1, 0, 1, 1] [1, 0, 1] = 3 := by
  decide

/-- The anchor `(2, 1)` at the last `2`-mer of `0101` counts: `0101` and `101` have the anchors
`(1, 0)`, `(0, 1)` and `(2, 1)`, two of them homologous for the offset `p = 1`. -/
example : numAnchors 2 [0, 1, 0, 1] [1, 0, 1] = 3 ∧ numHomologous 2 1 [0, 1, 0, 1] [1, 0, 1] = 2 ∧
    numSpurious 2 1 [0, 1, 0, 1] [1, 0, 1] = 1 := by
  decide

/-- A repeated `k`-mer gives spurious anchors beside the homologous ones: `000` against itself for
`k = 2` has four anchors, two of them homologous for the offset `p = 0`. -/
example : numAnchors 2 [0, 0, 0] [0, 0, 0] = 4 ∧ numHomologous 2 0 [0, 0, 0] [0, 0, 0] = 2 ∧
    numSpurious 2 0 [0, 0, 0] [0, 0, 0] = 2 := by
  decide

/-- The chaining cost `3 log 3`. -/
example : chainingCost 3 = 3 * Real.log 3 := by simp [chainingCost]

/-! ### The random-string law -/

/-- Over three letters with `θ = 1/4`, a letter stays with probability `3/4` and becomes each
other letter with probability `1/8`. -/
example : mutationProb 3 (1 / 4) 1 1 = 3 / 4 ∧ mutationProb 3 (1 / 4) 1 2 = 1 / 8 := by
  norm_num [mutationProb]

/-- With `n = 2`, `m = k = 1` and `p = 1`, `S′` copies the second letter of `S`. -/
example : sampleProb 3 (1 / 4) (n := 2) (m := 1) (k := 1) 1 (![0, 2], ![2]) = 1 / 12 ∧
    sampleProb 3 (1 / 4) (n := 2) (m := 1) (k := 1) 1 (![0, 2], ![0]) = 1 / 72 := by
  norm_num [sampleProb, mutationProb]

/-- With `n = m = 1`, `k = 2` and `p = 0`, both strings have two letters. -/
example : sampleProb 3 (1 / 4) (n := 1) (m := 1) (k := 2) 0 (![0, 1], ![0, 2]) = 1 / 96 := by
  simp [sampleProb, mutationProb, Fin.prod_univ_succ]
  norm_num

/-- Past the end of `S`, the letter `0` stands in: with `n = m = k = 1` and `p = 1`, the letter
`S′_0 = 0` counts as unmutated. -/
example : sampleProb 3 (1 / 4) (n := 1) (m := 1) (k := 1) 1 (![2], ![0]) = 1 / 4 := by
  norm_num [sampleProb, mutationProb]

/-- The law gives the pair `(02, 2)` the mass `1/12`. -/
example : law 3 (1 / 4) 2 1 1 1 {(![0, 2], ![2])} = ENNReal.ofReal (1 / 12) := by
  have h : law 3 (1 / 4) 2 1 1 1 {(![0, 2], ![2])} =
      ENNReal.ofReal (sampleProb 3 (1 / 4) (n := 2) (m := 1) (k := 1) 1 (![0, 2], ![2])) := by
    simp [law, Set.indicator_apply]
  rw [h]
  congr 1
  norm_num [sampleProb, mutationProb]

/-- Over the DNA alphabet with `n = 5`, `m = k = 2` and `p = 1`, the spurious anchor `(0, 1)`
is present with probability `1/16`. -/
example : (law 4 (1 / 10) 5 2 2 1).real
    {ω | IsAnchor 2 (List.ofFn ω.1) (List.ofFn ω.2) 0 1} = 1 / 16 := by
  rw [law_real_isAnchor_of_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num

/-! ### Parameters -/

/-- `α = -log₄ (1/4) = 1` for `θ = 3/4`. -/
example : mutationExponent (3 / 4) = 1 := by
  rw [mutationExponent, show (1 : ℝ) - 3 / 4 = 4⁻¹ by norm_num, Real.logb_inv,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- `α = -log₄ (1/2) = 1/2` for `θ = 1/2`. -/
theorem mutationExponent_half : mutationExponent (1 / 2) = 1 / 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mutationExponent, Real.logb, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_inv, Real.log_pow]
  field_simp
  norm_num

/-- `k = ⌈(3/2) log₄ 4⌉ = 2`, the ceiling rather than the floor. -/
example : seedLength (3 / 2) 4 = 2 := by
  rw [seedLength, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num),
    Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- `k = ⌈log₄ 16⌉ = 2`. -/
example : seedLength 1 16 = 2 := by
  rw [seedLength, Nat.cast_ofNat, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- `g(4) = (50/8) · 2 · log₄ 4 · ln 4 · 4^{2 · 1/2} = 50 ln 4` for `C = 2` and `θ = 1/2`. -/
theorem gapBound_two_half_four : gapBound 2 (1 / 2) 4 = 50 * Real.log 4 := by
  rw [gapBound, mutationExponent_half, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num),
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  ring

/-- `ζ = 1 / (6 g(4)) = 1 / (300 ln 4)` for `C = 2` and `θ = 1/2`. -/
example : gapParameter 2 (1 / 2) 4 = 1 / (300 * Real.log 4) := by
  rw [gapParameter, gapBound_two_half_four]
  ring

end DomainsTest.Biology.ComputationalBiology.SeedChainExtend
