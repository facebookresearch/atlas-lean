/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffTerminalPositions
import Mathlib.NumberTheory.Rayleigh
import MathlibExt.Combinatorics.WythoffMexGoldenRatio
import MathlibExt.Combinatorics.WythoffTerminalKomakHofstadter
import MathlibExt.Combinatorics.WythoffTerminalOnePPositions

/-!
# Komak's description of the P-positions of `K²`

In the game `K²`, Wythoff's game in which the positions `(x, y)` with `x + y ≤ 2` are terminal,
Komaki, Miyadera and Murakami (cited by Renard and Rigo as Komak et al.) describe the
P-positions through the golden ratio `φ` and the Komak sequence `g = komakG`: they are the pairs
`(⌊nφ⌋ + g(n) - 1, ⌊nφ²⌋ + g(n))` for `n ≥ 0`, their reflections, and the terminal positions
`(0, 0)` and `(1, 1)`. The set of `komak_pPositions` takes all terminal positions instead, which
gives the same set: the other four are the pairs at `n = 0` and `n = 1` and their reflections.
Their proof (their Theorem 3) shows directly that this set is stable and absorbing, through the
case analysis of their Lemmas 6–13.

This module does not repeat that analysis. Renard and Rigo's Proposition 16, the case `ℓ = 2` of
their Theorem 17, is already proved as `wythoffTerminal_two_pPositions`: the set
`wythoffTerminalPSet 2`, made of the terminal positions and the pairs `(aᵢ, bᵢ)` and `(bᵢ, aᵢ)` of
the mex sequences of `K²`, is stable and absorbing. We prove that the set of `komak_pPositions`
is that set: the pair at `n ≥ 2` is the mex pair at `i = n - 2`, and the pairs at `n = 0` and
`n = 1`, `(0, 1)` and `(0, 2)`, and their reflections are terminal.

Write `A(n) = ⌊nφ⌋ + g(n) - 1`, where `⌊nφ⌋ + g(n) ≥ 1` since `g(0) = 1`, and
`B(n) = ⌊nφ²⌋ + g(n)`. Two pairs of sequences `(aᵢ, bᵢ)` with
`(aᵢ)` strictly increasing and `bᵢ = aᵢ + i + 3`, all of whose terms are above `2` and which
take every integer above `2` as a term, with no `aᵢ` equal to any `bⱼ`, are equal. The mex
sequences form such a pair (`wythoffMex_properties`, Lemma 18), so it is enough that
`(A(i + 2), B(i + 2))` forms one too. This uses Rayleigh's theorem for the lower and upper
Wythoff numbers `⌊kφ⌋` and `⌊kφ²⌋`, `k ≥ 1` (Mathlib's
`Irrational.beattySeq_symmDiff_beattySeq_pos`), the identities `⌊⌊kφ⌋φ⌋ + 1 = ⌊kφ²⌋` and
`⌊(⌊kφ⌋ + 1)φ⌋ = ⌊kφ²⌋ + 1` for `k ≥ 1` (`floor_floor_mul_goldenRatio_mul_goldenRatio`), and
two consequences of the Hofstadter recursion `komakG_hofstadter`: `g(⌊kφ⌋ + 1) = 1 - g(k)` for
`k ≥ 1`, and `g(n) = 1` when `n ≥ 2` and `n - 1` is no lower Wythoff number. So, for `k ≥ 1`,
the values `B(k)` and `A(⌊kφ⌋ + 1)` are `⌊kφ²⌋` and `⌊kφ²⌋ + 1` in some order, and
`A(n) = ⌊nφ⌋` for every other `n ≥ 2`.

## References

* Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions or Blocking
  Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6, Theorem 2, Proposition 16,
  Theorem 17 and Lemma 18.
* Kahori Komaki, Ryohei Miyadera and Aoi Murakami, *A Variant of Wythoff's Game Defined by
  Hofstadter's G-Sequence*, arXiv:2510.11767v3 (2026), Theorem 3 and Lemmas 6–13.
-/

open scoped goldenRatio symmDiff

namespace MetaMathlibExt

namespace komak_pPositions

-- The lower and upper Wythoff sequences `⌊nφ⌋` and `⌊nφ²⌋`, and the two coordinates `A(n)` and
-- `B(n)` of Komak's pairs.
private noncomputable def low (n : ℕ) : ℕ := ⌊(n : ℝ) * φ⌋₊

private noncomputable def up (n : ℕ) : ℕ := ⌊(n : ℝ) * φ ^ 2⌋₊

private noncomputable def kA (n : ℕ) : ℕ := low n + komakG n - 1

private noncomputable def kB (n : ℕ) : ℕ := up n + komakG n

private theorem up_eq (n : ℕ) : up n = low n + n := by
  rw [up, low, Real.goldenRatio_sq, mul_add, mul_one, Nat.floor_add_natCast (by positivity)]

private theorem le_low (k : ℕ) : k ≤ low k :=
  Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg k) Real.one_lt_goldenRatio.le)

private theorem low_strictMono : StrictMono low := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h : (k : ℝ) * φ + 1 ≤ ((k + 1 : ℕ) : ℝ) * φ := by
    push_cast
    nlinarith [Real.one_lt_goldenRatio]
  calc low k < low k + 1 := Nat.lt_succ_self _
    _ = ⌊(k : ℝ) * φ + 1⌋₊ := (Nat.floor_add_one (by positivity)).symm
    _ ≤ low (k + 1) := Nat.floor_mono h

private theorem up_add_two_le {m k : ℕ} (h : m < k) : up m + 2 ≤ up k := by
  rw [up_eq, up_eq]
  have := low_strictMono h
  omega

private theorem low_le_iff (k N : ℕ) : low k ≤ N ↔ k ≤ hofstadterF 2 N :=
  floor_mul_goldenRatio_le_iff k N

private theorem low_zero : low 0 = 0 := by
  simp [low]

private theorem low_one : low 1 = 1 :=
  le_antisymm ((low_le_iff 1 1).2 (by decide)) (le_low 1)

-- For `k ≥ 1`: `⌊⌊kφ⌋φ⌋ + 1 = ⌊kφ²⌋` and `⌊(⌊kφ⌋ + 1)φ⌋ = ⌊kφ²⌋ + 1`.
private theorem low_low {k : ℕ} (hk : 1 ≤ k) :
    low (low k) + 1 = up k ∧ low (low k + 1) = up k + 1 := by
  have h := floor_floor_mul_goldenRatio_mul_goldenRatio hk
  refine ⟨h.1, ?_⟩
  change ⌊((low k + 1 : ℕ) : ℝ) * φ⌋₊ = up k + 1
  rw [Nat.cast_add_one]
  exact h.2

private theorem low_two : low 2 = 3 := by
  have h := (low_low (le_refl 1)).2
  rw [low_one, up_eq, low_one] at h
  exact h

-- For a slope `r ≥ 0`, a natural number is a term `⌊kr⌋` with `k > 0` of the Beatty sequence of
-- `r`, indexed by the integers, exactly when it is `⌊kr⌋` for a natural number `k ≥ 1`.
private theorem mem_beattySeq_pos {r : ℝ} (hr : 0 ≤ r) (v : ℕ) :
    (v : ℤ) ∈ {beattySeq r k | k > 0} ↔ ∃ k : ℕ, 1 ≤ k ∧ ⌊(k : ℝ) * r⌋₊ = v := by
  constructor
  · rintro ⟨k, hk, hkv⟩
    lift k to ℕ using hk.le
    refine ⟨k, by exact_mod_cast hk, ?_⟩
    rw [beattySeq, Int.cast_natCast, ← Int.natCast_floor_eq_floor (by positivity)] at hkv
    exact_mod_cast hkv
  · rintro ⟨k, hk, hkv⟩
    refine ⟨k, by exact_mod_cast hk, ?_⟩
    rw [beattySeq, Int.cast_natCast, ← Int.natCast_floor_eq_floor (by positivity), hkv]

private theorem holderConjugate_goldenRatio : Real.HolderConjugate φ (φ ^ 2) := by
  rw [Real.holderConjugate_iff]
  refine ⟨Real.one_lt_goldenRatio, ?_⟩
  rw [← inv_pow, Real.inv_goldenRatio]
  linear_combination Real.goldenConj_sq

-- Rayleigh's theorem for `φ` and `φ²`: every integer `v ≥ 1` is `⌊kφ⌋` for some `k ≥ 1` or
-- `⌊mφ²⌋` for some `m ≥ 1`, but not both.
private theorem rayleigh {v : ℕ} (hv : 1 ≤ v) :
    ((∃ k, 1 ≤ k ∧ low k = v) ∨ ∃ m, 1 ≤ m ∧ up m = v) ∧
      ¬ ((∃ k, 1 ≤ k ∧ low k = v) ∧ ∃ m, 1 ≤ m ∧ up m = v) := by
  have h := Irrational.beattySeq_symmDiff_beattySeq_pos holderConjugate_goldenRatio
    Real.goldenRatio_irrational
  have hv' : (v : ℤ) ∈ {beattySeq φ k | k > 0} ∆ {beattySeq (φ ^ 2) k | k > 0} := by
    rw [h, Set.mem_ofPred_eq]
    exact_mod_cast hv
  rw [Set.mem_symmDiff, mem_beattySeq_pos Real.goldenRatio_pos.le,
    mem_beattySeq_pos (by positivity)] at hv'
  change ((∃ k, 1 ≤ k ∧ low k = v) ∧ ¬ ∃ m, 1 ≤ m ∧ up m = v) ∨
    ((∃ m, 1 ≤ m ∧ up m = v) ∧ ¬ ∃ k, 1 ≤ k ∧ low k = v) at hv'
  rcases hv' with ⟨hl, hu⟩ | ⟨hu, hl⟩
  · exact ⟨Or.inl hl, fun h => hu h.2⟩
  · exact ⟨Or.inr hu, fun h => hl h.1⟩

-- With Hofstadter's G-sequence `G`: `G(⌊kφ⌋) = k` and `G(⌊kφ⌋ - 1) = k - 1` for `k ≥ 1`. With the
-- recursion `komakG_hofstadter` they give `g(⌊kφ⌋ + 1) = 1 - g(k)` for `k ≥ 1`, and `g(n) = 1`
-- when `n ≥ 2` and `n - 1` is no lower Wythoff number.
private theorem hofstadterF_low {k : ℕ} (hk : 1 ≤ k) :
    hofstadterF 2 (low k) = k ∧ hofstadterF 2 (low k - 1) = k - 1 := by
  have hlow := le_low k
  have h1 := (low_le_iff k (low k)).1 le_rfl
  have h2 := (low_le_iff (k + 1) (low k)).not.1 (not_le.2 (low_strictMono (Nat.lt_succ_self k)))
  have h3 := (low_le_iff (k - 1) (low k - 1)).1
    (by have := low_strictMono (show k - 1 < k by omega); omega)
  have h4 := (low_le_iff k (low k - 1)).not.1 (by omega)
  omega

private theorem komakG_le_one (n : ℕ) : komakG n ≤ 1 := by
  rw [komakG]
  split_ifs <;> omega

private theorem komakG_low_succ {k : ℕ} (hk : 1 ≤ k) : komakG (low k + 1) = 1 - komakG k := by
  obtain ⟨-, -, hrec⟩ := komakG_hofstadter
  have hlow := le_low k
  obtain ⟨h1, h2⟩ := hofstadterF_low hk
  rw [hrec _ (by omega), show low k + 1 - 1 = low k by omega,
    show low k + 1 - 2 = low k - 1 by omega, h1, h2, ite_eq_left (by omega)]

private theorem komakG_of_not_low {n : ℕ} (hn : 2 ≤ n) (h : ¬ ∃ k, 1 ≤ k ∧ low k = n - 1) :
    komakG n = 1 := by
  obtain ⟨-, -, hrec⟩ := komakG_hofstadter
  rw [hrec n hn]
  split_ifs with hlt
  · refine absurd ⟨hofstadterF 2 (n - 1), by omega, ?_⟩ h
    have h1 := (low_le_iff (hofstadterF 2 (n - 1)) (n - 1)).2 le_rfl
    have h2 := (low_le_iff (hofstadterF 2 (n - 1)) (n - 2)).not.2 (by omega)
    omega
  · rfl

private theorem komakG_two : komakG 2 = 1 := by
  have h := komakG_low_succ (le_refl 1)
  rwa [low_one, komakG_one] at h

-- The properties of Komak's pairs `(A(n), B(n))` for `n ≥ 2`.
private theorem kB_eq {n : ℕ} (hn : 1 ≤ n) : kB n = kA n + n + 1 := by
  unfold kA kB
  rw [up_eq]
  have := le_low n
  omega

private theorem kA_lt_kA_succ {n : ℕ} (hn : 2 ≤ n) : kA n < kA (n + 1) := by
  unfold kA
  have hmono := low_strictMono (show n < n + 1 by omega)
  have hg := komakG_le_one n
  have hg' := komakG_le_one (n + 1)
  have hlow := le_low n
  by_cases h0 : komakG (n + 1) = 0
  · -- Then `n = ⌊kφ⌋` with `k ≥ 1`, and `⌊(n + 1)φ⌋ = ⌊nφ⌋ + 2`.
    obtain ⟨k, hk, hkn⟩ : ∃ k, 1 ≤ k ∧ low k = n + 1 - 1 := by
      by_contra hno
      have := komakG_of_not_low (by omega) hno
      omega
    obtain ⟨h1, h2⟩ := low_low hk
    obtain rfl : n = low k := by omega
    omega
  · omega

private theorem three_le_kA {n : ℕ} (hn : 2 ≤ n) : 3 ≤ kA n := by
  induction n, hn using Nat.le_induction with
  | base =>
    unfold kA
    rw [low_two, komakG_two]
  | succ n hn ih => exact ih.trans (kA_lt_kA_succ hn).le

private theorem kA_ne_kB {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) : kA n ≠ kB m := by
  unfold kA kB
  have hgm := komakG_le_one m
  by_cases h : ∃ k, 1 ≤ k ∧ low k = n - 1
  · obtain ⟨k, hk, hkn⟩ := h
    obtain rfl : n = low k + 1 := by omega
    rw [komakG_low_succ hk, (low_low hk).2]
    have hgk := komakG_le_one k
    rcases lt_trichotomy m k with hmk | rfl | hkm
    · have := up_add_two_le hmk
      omega
    · omega
    · have := up_add_two_le hkm
      omega
  · rw [komakG_of_not_low hn h]
    intro heq
    have hlow := le_low n
    have hupm : m ≤ up m := by rw [up_eq]; omega
    rcases (show komakG m = 0 ∨ komakG m = 1 by omega) with h0 | h1
    · exact (rayleigh (show 1 ≤ up m by omega)).2 ⟨⟨n, by omega, by omega⟩, m, by omega, rfl⟩
    · have hinj : low n = low (low m + 1) := by rw [(low_low (by omega : 1 ≤ m)).2]; omega
      exact h ⟨m, by omega, by have := low_strictMono.injective hinj; omega⟩

private theorem cover {v : ℕ} (hv : 3 ≤ v) : ∃ n, 2 ≤ n ∧ (kA n = v ∨ kB n = v) := by
  rcases (rayleigh (by omega : 1 ≤ v)).1 with ⟨n, hn, rfl⟩ | ⟨k, hk, rfl⟩
  · have hn2 : 2 ≤ n := by
      by_contra h
      obtain rfl : n = 1 := by omega
      rw [low_one] at hv
      omega
    by_cases h : ∃ k, 1 ≤ k ∧ low k = n - 1
    · obtain ⟨k, hk, hkn⟩ := h
      obtain rfl : n = low k + 1 := by omega
      have h2 := (low_low hk).2
      have hgk := komakG_le_one k
      by_cases hg : komakG k = 1
      · -- `B(k) = ⌊kφ²⌋ + 1 = ⌊(⌊kφ⌋ + 1)φ⌋`, and `k ≥ 2` since `g(1) = 0`.
        have hk2 : 2 ≤ k := by
          by_contra hk2
          obtain rfl : k = 1 := by omega
          rw [komakG_one] at hg
          omega
        refine ⟨k, hk2, Or.inr ?_⟩
        unfold kB
        omega
      · refine ⟨low k + 1, hn2, Or.inl ?_⟩
        unfold kA
        rw [komakG_low_succ hk]
        omega
    · exact ⟨n, hn2, Or.inl (by unfold kA; rw [komakG_of_not_low hn2 h]; omega)⟩
  · have hk2 : 2 ≤ k := by
      by_contra h
      obtain rfl : k = 1 := by omega
      rw [up_eq, low_one] at hv
      omega
    have hgk := komakG_le_one k
    by_cases hg : komakG k = 1
    · -- `A(⌊kφ⌋ + 1) = ⌊kφ²⌋`, since `g(⌊kφ⌋ + 1) = 0`.
      refine ⟨low k + 1, by have := le_low k; omega, Or.inl ?_⟩
      unfold kA
      rw [komakG_low_succ hk, hg, (low_low hk).2]
      omega
    · exact ⟨k, hk2, Or.inr (by unfold kB; omega)⟩

-- Let `(a, b)` and `(a', b')` be pairs of sequences with `a` and `a'` strictly increasing,
-- `b j = a j + j + c` and `b' j = a' j + j + c` for a fixed `c > 0`, all terms of `a` and `a'`
-- above `ℓ`, every integer above `ℓ` a term of `a` or `b` and a term of `a'` or `b'`, no term of
-- `a` equal to a term of `b`, and none of `a'` equal to one of `b'`. Then `a = a'`: if the pairs
-- agree below `i`, then `a i` is a term of `a'` or `b'` with index at least `i`, so `a' i ≤ a i`,
-- and symmetrically.
private theorem le_of_split {a b a' b' : ℕ → ℕ} {ℓ i : ℕ} (ha : StrictMono a)
    (hab : ∀ n m, a n ≠ b m) (hi : ℓ < a i)
    (hcov : ∀ j, ℓ < j → (∃ n, a' n = j) ∨ ∃ n, b' n = j)
    (ha' : Monotone a') (hb' : Monotone b') (hlt : a' i < b' i)
    (hIH : ∀ j < i, a j = a' j ∧ b j = b' j) : a' i ≤ a i := by
  rcases hcov (a i) hi with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases lt_or_ge k i with hki | hki
    · exact absurd ((hIH k hki).1.trans hk) (ha.injective.ne hki.ne)
    · rw [← hk]
      exact ha' hki
  · rcases lt_or_ge k i with hki | hki
    · exact absurd ((hIH k hki).2.trans hk).symm (hab i k)
    · rw [← hk]
      exact hlt.le.trans (hb' hki)

private theorem eq_of_split {a b a' b' : ℕ → ℕ} {ℓ c : ℕ} (ha : StrictMono a)
    (ha' : StrictMono a') (hb : ∀ j, b j = a j + j + c) (hb' : ∀ j, b' j = a' j + j + c)
    (hc : 0 < c) (hab : ∀ n m, a n ≠ b m) (hab' : ∀ n m, a' n ≠ b' m)
    (hgt : ∀ n, ℓ < a n) (hgt' : ∀ n, ℓ < a' n)
    (hcov : ∀ j, ℓ < j → (∃ n, a n = j) ∨ ∃ n, b n = j)
    (hcov' : ∀ j, ℓ < j → (∃ n, a' n = j) ∨ ∃ n, b' n = j) (i : ℕ) : a i = a' i := by
  have hbm : Monotone b := fun x y hxy => by
    rw [hb, hb]
    have := ha.monotone hxy
    omega
  have hbm' : Monotone b' := fun x y hxy => by
    rw [hb', hb']
    have := ha'.monotone hxy
    omega
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hIH : ∀ j < i, a j = a' j ∧ b j = b' j :=
      fun j hj => ⟨ih j hj, by rw [hb, hb', ih j hj]⟩
    have hIH' : ∀ j < i, a' j = a j ∧ b' j = b j :=
      fun j hj => ⟨(hIH j hj).1.symm, (hIH j hj).2.symm⟩
    exact le_antisymm
      (le_of_split ha' hab' (hgt' i) hcov ha.monotone hbm (by rw [hb]; omega) hIH')
      (le_of_split ha hab (hgt i) hcov' ha'.monotone hbm' (by rw [hb']; omega) hIH)

-- The mex pair `(aᵢ, bᵢ)` of `K²` is Komak's pair `(A(i + 2), B(i + 2))`.
private theorem wythoffMexA_two_eq (i : ℕ) : wythoffMexA 2 i = kA (i + 2) := by
  obtain ⟨hmono, -, hcov, hdisj, -, -⟩ := wythoffMex_properties 2 (by decide)
  refine eq_of_split (ℓ := 2) (c := 3) (b := wythoffMexB 2) (a' := fun j => kA (j + 2))
    (b' := fun j => kB (j + 2)) hmono
    (strictMono_nat_of_lt_succ fun j => kA_lt_kA_succ (by omega))
    (fun j => by unfold wythoffMexB; omega)
    (fun j => by have := kB_eq (show 1 ≤ j + 2 by omega); omega) (by decide) hdisj
    (fun n m => kA_ne_kB (by omega) (by omega)) (fun n => (hcov _).2 (Or.inl ⟨n, rfl⟩))
    (fun n => by have := three_le_kA (show 2 ≤ n + 2 by omega); omega)
    (fun j hj => (hcov j).1 hj) (fun j hj => ?_) i
  obtain ⟨n, hn, h⟩ := cover hj
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
  exact h.imp (fun h => ⟨i, h⟩) (fun h => ⟨i, h⟩)

private theorem wythoffMexB_two_eq (i : ℕ) : wythoffMexB 2 i = kB (i + 2) := by
  have := kB_eq (show 1 ≤ i + 2 by omega)
  unfold wythoffMexB
  rw [wythoffMexA_two_eq]
  omega

private theorem kA_zero : kA 0 = 0 := by
  unfold kA
  rw [low_zero, komakG_zero]

private theorem kB_zero : kB 0 = 1 := by
  unfold kB
  rw [up_eq, low_zero, komakG_zero]

private theorem kA_one : kA 1 = 0 := by
  unfold kA
  rw [low_one, komakG_one]

private theorem kB_one : kB 1 = 2 := by
  unfold kB
  rw [up_eq, low_one, komakG_one]

end komak_pPositions

open komak_pPositions in
/-- **Komak's description of the P-positions of $K^2$.** Let $\varphi$ be the golden ratio
and $g$ the sequence of Komak et al. Let $S$ be the set of pairs $(x, y)$ of natural numbers
with $x + y \le 2$, together with the pairs
$(\lfloor n\varphi \rfloor + g(n) - 1, \lfloor n\varphi^2 \rfloor + g(n))$ and
$(\lfloor n\varphi^2 \rfloor + g(n), \lfloor n\varphi \rfloor + g(n) - 1)$ for all $n \ge 0$.
In the game $K^2$ (Wythoff's game in which the positions with $x + y \le 2$ are terminal),
no move leads from a position in $S$ to a position in $S$, and from every position outside
$S$ some move leads to a position in $S$.

These two properties determine the set of P-positions, so the P-positions of $K^2$ are
exactly the positions in $S$. The source omits the terminal positions $(0, 0)$ and $(1, 1)$,
which are P-positions since no move leaves them; they are included here.

Source: Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions
or Blocking Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6,
Theorem 2 (`jis-2026-26.1.6-thm-2`). -/
public theorem komak_pPositions :
    let S : Set (ℕ × ℕ) := {p | p.1 + p.2 ≤ 2} ∪ {p | ∃ n : ℕ,
      p = (⌊(n : ℝ) * Real.goldenRatio⌋₊ + komakG n - 1,
        ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋₊ + komakG n) ∨
      p = (⌊(n : ℝ) * Real.goldenRatio ^ 2⌋₊ + komakG n,
        ⌊(n : ℝ) * Real.goldenRatio⌋₊ + komakG n - 1)}
    (∀ x y, x ∈ S → wythoffTerminalMove 2 x y → y ∉ S) ∧
      ∀ x, x ∉ S → ∃ y, wythoffTerminalMove 2 x y ∧ y ∈ S := by
  intro S
  -- `S` is the set of `wythoffTerminal_two_pPositions`.
  have hS : S = wythoffTerminalPSet 2 := by
    change {p : ℕ × ℕ | p.1 + p.2 ≤ 2} ∪ {p | ∃ n : ℕ, p = (kA n, kB n) ∨ p = (kB n, kA n)} = _
    ext ⟨x, y⟩
    simp only [wythoffTerminalPSet, Set.mem_union, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact Or.inl h
      · rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn
        · left
          rw [kA_zero, kB_zero]
          decide
        · left
          rw [kA_one, kB_one]
        · obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
          exact Or.inr ⟨i, Or.inl ⟨(wythoffMexA_two_eq i).symm, (wythoffMexB_two_eq i).symm⟩⟩
      · rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn
        · left
          rw [kA_zero, kB_zero]
          decide
        · left
          rw [kA_one, kB_one]
        · obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
          exact Or.inr ⟨i, Or.inr ⟨(wythoffMexB_two_eq i).symm, (wythoffMexA_two_eq i).symm⟩⟩
    · rintro (h | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i + 2, Or.inl ⟨wythoffMexA_two_eq i, wythoffMexB_two_eq i⟩⟩
      · exact Or.inr ⟨i + 2, Or.inr ⟨wythoffMexB_two_eq i, wythoffMexA_two_eq i⟩⟩
  rw [hS]
  exact wythoffTerminal_two_pPositions

end MetaMathlibExt
