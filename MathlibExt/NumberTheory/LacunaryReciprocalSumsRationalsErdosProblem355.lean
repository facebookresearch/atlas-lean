/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lacunary sequences whose reciprocal sums contain an interval of rationals

This module defines lacunarity and the existence of an interval of rational finite reciprocal
sums. The construction uses finite blocks with bounded consecutive ratios and divisible endpoints.

Sources:
* T. F. Bloom, Erdős Problems, Problem #355, https://www.erdosproblems.com/355.
* W. van Doorn and V. Kovač, Lacunary sequences whose reciprocal sums represent all rationals in
  an interval, arXiv:2509.24971 (2025), https://arxiv.org/abs/2509.24971; published in
  Acta Arithmetica (2026), https://doi.org/10.4064/aa251001-13-1.

UnsolvedMath record UM-30006835 (`EP-355`), dataset ulamai/UnsolvedMath v1.8.0.

The sequence is `a : ℕ → ℕ` with positive terms and `a (n + 1) ≥ c · a n` for a fixed `c > 1`, so it
is strictly increasing; `A'` is a finite set of its terms. Compared with the formal-conjectures
statement `ErdosProblems/355.lean` (equivalent; no code imported).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.LacunaryReciprocalSumsRationalsErdosProblem355Wanted

/-- `a` is a lacunary sequence of positive integers: `a (n + 1) ≥ c * a n` for all `n`, for some
`c > 1`. -/
def IsLacunary (a : ℕ → ℕ) : Prop :=
  (∀ n, 0 < a n) ∧ ∃ c : ℝ, 1 < c ∧ ∀ n, c * a n ≤ a (n + 1)

/-- Erdős Problem 355: there are a lacunary sequence `a` and a nonempty open interval `(u, v)` such
that every rational in `(u, v)` is `∑_{m ∈ S} 1/m` for a finite set `S` of terms of `a`. -/
def lacunaryReciprocalSumsContainRationalInterval : Prop :=
  ∃ a : ℕ → ℕ, IsLacunary a ∧ ∃ u v : ℝ, u < v ∧ ∀ q : ℚ, u < q → (q : ℝ) < v →
    ∃ S : Finset ℕ, (∀ m ∈ S, m ∈ Set.range a) ∧ ∑ m ∈ S, (1 : ℚ) / m = q

private def blockLength (k : ℕ) : ℕ := 2 * (k + 2) + 1

private def blockStart (k : ℕ) : ℕ := k * k + 4 * k

private lemma blockStart_succ (k : ℕ) :
    blockStart (k + 1) = blockStart k + blockLength k := by
  simp only [blockStart, blockLength]
  ring

private lemma blockStart_strictMono : StrictMono blockStart := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [blockStart_succ]
  simp [blockLength]

private lemma exists_stage (i : ℕ) : ∃ k, i < blockStart (k + 1) := by
  refine ⟨i, ?_⟩
  simp only [blockStart]
  nlinarith

private def stage (i : ℕ) : ℕ := Nat.find (exists_stage i)

private lemma stage_bounds (i : ℕ) :
    blockStart (stage i) ≤ i ∧ i < blockStart (stage i + 1) := by
  refine ⟨?_, Nat.find_spec (exists_stage i)⟩
  cases h : stage i with
  | zero => simp [blockStart]
  | succ k =>
    have := Nat.find_min (exists_stage i) (by change k < stage i; omega)
    omega

private lemma stage_eq (i k : ℕ) (h₁ : blockStart k ≤ i)
    (h₂ : i < blockStart (k + 1)) : stage i = k := by
  have hs := stage_bounds i
  apply le_antisymm
  · by_contra h
    have := blockStart_strictMono.monotone (by omega : k + 1 ≤ stage i)
    omega
  · by_contra h
    have := blockStart_strictMono.monotone (by omega : stage i + 1 ≤ k)
    omega

private def bridge (k : ℕ) : ℕ := (k + 1) * (2 ^ (k + 3) / (k + 1))

private lemma pow_bound (k : ℕ) : 2 * (k + 1) ≤ 2 ^ (k + 2) := by
  simpa only [pow_succ, Nat.mul_comm] using
    Nat.mul_le_mul_left 2 (Nat.le_of_lt (Nat.lt_two_pow_self (n := k + 1)))

private lemma bridge_bounds (k : ℕ) :
    3 * 2 ^ (k + 2) ≤ 2 * bridge k ∧ bridge k ≤ 2 * 2 ^ (k + 2) := by
  have hd := Nat.div_add_mod (2 ^ (k + 3)) (k + 1)
  have hm := Nat.mod_lt (2 ^ (k + 3)) (by omega : 0 < k + 1)
  have hp := pow_bound k
  have he : 2 ^ (k + 3) = 2 ^ (k + 2) * 2 := by
    rw [show k + 3 = k + 2 + 1 by omega, pow_succ]
  dsimp [bridge]
  rw [he] at hd hm ⊢
  constructor <;> omega

private lemma bridge_pos (k : ℕ) : 0 < bridge k := by
  have := (bridge_bounds k).1
  have : 0 < 2 ^ (k + 2) := pow_pos (by omega) _
  omega

private def endpoint : ℕ → ℕ
  | 0 => 1
  | k + 1 => endpoint k * bridge k * 2 ^ (k + 2)

private lemma endpoint_pos (k : ℕ) : 0 < endpoint k := by
  induction k with
  | zero => norm_num [endpoint]
  | succ k ih => exact Nat.mul_pos (Nat.mul_pos ih (bridge_pos k)) (by positivity)

private def block (k t : ℕ) : ℕ :=
  if t ≤ k + 2 then endpoint k * 2 ^ t
  else endpoint k * bridge k * 2 ^ (t - (k + 2) - 1)

private def sequence (i : ℕ) : ℕ := block (stage i) (i - blockStart (stage i))

private lemma block_zero (k : ℕ) : block k 0 = endpoint k := by
  simp [block]

private lemma block_last (k : ℕ) : block k (blockLength k) = endpoint (k + 1) := by
  have h : ¬ blockLength k ≤ k + 2 := by dsimp [blockLength]; omega
  have he : blockLength k - (k + 2) - 1 = k + 2 := by dsimp [blockLength]; omega
  simp only [block, ite_eq_right h, he, endpoint]

private lemma sequence_block (k t : ℕ) (ht : t ≤ blockLength k) :
    sequence (blockStart k + t) = block k t := by
  obtain h | h := lt_or_eq_of_le ht
  · have hs : stage (blockStart k + t) = k :=
      stage_eq _ _ (by omega) (by rw [blockStart_succ]; omega)
    simp [sequence, hs]
  · rw [h, ← blockStart_succ]
    have hs : stage (blockStart (k + 1)) = k + 1 :=
      stage_eq _ _ (by omega) (blockStart_strictMono (by omega))
    simp [sequence, hs, block_zero, block_last]

private lemma sequence_endpoint (k : ℕ) : sequence (blockStart k) = endpoint k := by
  simpa only [Nat.add_zero, block_zero] using sequence_block k 0 (Nat.zero_le _)

private lemma sequence_zero : sequence 0 = 1 := by
  simpa [blockStart, endpoint] using sequence_endpoint 0

private lemma sequence_pos (i : ℕ) : 0 < sequence i := by
  unfold sequence block
  split_ifs
  · exact Nat.mul_pos (endpoint_pos _) (by positivity)
  · exact Nat.mul_pos (Nat.mul_pos (endpoint_pos _) (bridge_pos _)) (by positivity)

private lemma block_growth (k t : ℕ) :
    3 * block k t ≤ 2 * block k (t + 1) ∧ block k (t + 1) ≤ 2 * block k t := by
  obtain h | h | h := lt_trichotomy t (k + 2)
  · have h' : t + 1 ≤ k + 2 := by omega
    have he : block k (t + 1) = 2 * block k t := by
      simp only [block, ite_eq_left (by omega : t ≤ k + 2), ite_eq_left h', pow_succ]
      ring
    rw [he]
    constructor <;> omega
  · subst t
    have he : k + 2 + 1 - (k + 2) - 1 = 0 := by omega
    simp only [block, ite_eq_left (by omega : k + 2 ≤ k + 2),
      ite_eq_right (by omega : ¬ k + 2 + 1 ≤ k + 2), he, pow_zero, Nat.mul_one]
    obtain ⟨h₁, h₂⟩ := bridge_bounds k
    constructor
    · convert Nat.mul_le_mul_left (endpoint k) h₁ using 1 <;> ring
    · convert Nat.mul_le_mul_left (endpoint k) h₂ using 1; ring
  · have he : t + 1 - (k + 2) - 1 = (t - (k + 2) - 1) + 1 := by omega
    have hg : block k (t + 1) = 2 * block k t := by
      simp only [block, ite_eq_right (by omega : ¬ t ≤ k + 2),
        ite_eq_right (by omega : ¬ t + 1 ≤ k + 2), he, pow_succ]
      ring
    rw [hg]
    constructor <;> omega

private lemma sequence_growth (i : ℕ) :
    3 * sequence i ≤ 2 * sequence (i + 1) ∧ sequence (i + 1) ≤ 2 * sequence i := by
  have hb := stage_bounds i
  let k := stage i
  let t := i - blockStart k
  have hi : i = blockStart k + t := by dsimp [k, t]; omega
  have ht : t < blockLength k := by
    have := hb.2
    rw [blockStart_succ] at this
    dsimp [t, k]
    omega
  rw [hi, sequence_block k t (by omega)]
  rw [Nat.add_assoc, sequence_block k (t + 1) (by omega)]
  exact block_growth k t

private lemma sequence_strictMono : StrictMono sequence := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hg := (sequence_growth i).1
  have hp := sequence_pos i
  omega

private lemma block_dvd (k t : ℕ) (ht : t ≤ blockLength k) :
    block k t ∣ endpoint (k + 1) := by
  dsimp [block, endpoint]
  split_ifs with h
  · obtain ⟨d, hd⟩ := Nat.pow_dvd_pow 2 h
    refine ⟨bridge k * d, ?_⟩
    rw [hd]
    ring
  · have h' : t - (k + 2) - 1 ≤ k + 2 := by dsimp [blockLength] at ht; omega
    obtain ⟨d, hd⟩ := Nat.pow_dvd_pow 2 h'
    refine ⟨d, ?_⟩
    rw [hd]
    ring

private lemma endpoint_dvd_succ (k : ℕ) : endpoint k ∣ endpoint (k + 1) := by
  refine ⟨bridge k * 2 ^ (k + 2), ?_⟩
  simp only [endpoint]
  ring

private lemma prefix_dvd_endpoint (k : ℕ) :
    ∀ i ≤ blockStart k, sequence i ∣ endpoint k := by
  induction k with
  | zero =>
    intro i hi
    have : i = 0 := by simpa [blockStart] using hi
    subst i
    rw [sequence_zero]
    exact one_dvd _
  | succ k ih =>
    intro i hi
    by_cases h : i ≤ blockStart k
    · exact (ih i h).trans (endpoint_dvd_succ k)
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (by omega : blockStart k ≤ i)
      rw [blockStart_succ] at hi
      have ht : t ≤ blockLength k := by omega
      rw [sequence_block k t ht]
      exact block_dvd k t ht

private lemma denominator_dvd_endpoint (q : ℕ) (hq : 0 < q) : q ∣ endpoint q := by
  have hd : q = (q - 1) + 1 := by omega
  rw [hd, endpoint]
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_right
  exact ⟨2 ^ (q - 1 + 3) / (q - 1 + 1), rfl⟩

private lemma coin_coverage (M : ℕ) (b : ℕ → ℕ) (hlast : b M = 1)
    (hg : ∀ i < M, b i ≤ 2 * b (i + 1)) (p : ℕ) (hp : p < 2 * b 0) :
    ∃ T : Finset ℕ, (∀ i ∈ T, i ≤ M) ∧ ∑ i ∈ T, b i = p := by
  induction M generalizing b p with
  | zero =>
    have h : p = 0 ∨ p = 1 := by omega
    obtain rfl | rfl := h
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{0}, by simp, by simp [hlast]⟩
  | succ M ih =>
    let r := if p < b 0 then p else p - b 0
    have hr : r < 2 * b 1 := by
      have hg0 : b 0 ≤ 2 * b 1 := by simpa only [Nat.zero_add] using hg 0 (by omega)
      dsimp [r]
      split_ifs <;> omega
    obtain ⟨T, hT, hs⟩ := ih (fun i => b (i + 1)) hlast
      (fun i hi => hg (i + 1) (by omega)) r hr
    let U := T.image Nat.succ
    have hU : ∀ i ∈ U, i ≤ M + 1 := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have := hT j hj
      omega
    have hsum : ∑ i ∈ U, b i = r := by
      dsimp [U]
      rw [Finset.sum_image]
      · exact hs
      · intro i _ j _ h
        exact Nat.succ.inj h
    by_cases h : p < b 0
    · exact ⟨U, hU, by simpa only [r, ite_eq_left h] using hsum⟩
    · refine ⟨insert 0 U, ?_, ?_⟩
      · intro i hi
        obtain rfl | hi := Finset.mem_insert.mp hi
        · omega
        · exact hU i hi
      · have hzero : 0 ∉ U := by simp [U]
        rw [Finset.sum_insert hzero, hsum]
        dsimp [r]
        rw [ite_eq_right h]
        omega

private lemma reciprocal_representation (q : ℚ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    ∃ S : Finset ℕ, (∀ m ∈ S, m ∈ Set.range sequence) ∧ ∑ m ∈ S, (1 : ℚ) / m = q := by
  let D := endpoint q.den
  let M := blockStart q.den
  let b := fun i => D / sequence i
  have hD : 0 < D := endpoint_pos _
  have hqD : q.den ∣ D := denominator_dvd_endpoint q.den q.den_pos
  have hb : ∀ i ≤ M, b i * sequence i = D := by
    intro i hi
    exact Nat.div_mul_cancel (prefix_dvd_endpoint q.den i hi)
  have hlast : b M = 1 := by
    dsimp [b, M, D]
    rw [sequence_endpoint, Nat.div_self (endpoint_pos _)]
  have hg : ∀ i < M, b i ≤ 2 * b (i + 1) := by
    intro i hi
    apply Nat.le_of_mul_le_mul_right _ (sequence_pos i)
    have he := hb i (by omega)
    have he' := hb (i + 1) (by omega)
    have h := Nat.mul_le_mul_left (b (i + 1)) (sequence_growth i).2
    nlinarith only [he, he', h]
  have hb₀ : b 0 = D := by simp [b, sequence_zero]
  let p := q.num.natAbs * (D / q.den)
  have hnum : (q.num.natAbs : ℚ) = q.num := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq₀.le))
  have hpD : (p : ℚ) = q * D := by
    dsimp [p]
    push_cast
    rw [hnum]
    have hdiv : ((D / q.den : ℕ) : ℚ) * q.den = D := by
      exact_mod_cast Nat.div_mul_cancel hqD
    have hdv : ((D / q.den : ℕ) : ℚ) = (D : ℚ) / q.den :=
      (eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)).mpr hdiv
    rw [hdv]
    calc
      _ = (q.num : ℚ) / q.den * D := by ring
      _ = q * D := by rw [Rat.num_div_den]
  have hp : p < 2 * b 0 := by
    rw [hb₀]
    have h : (p : ℚ) < D := by
      rw [hpD]
      simpa using mul_lt_mul_of_pos_right hq₁ (Nat.cast_pos.mpr hD : (0 : ℚ) < D)
    have : p < D := by exact_mod_cast h
    omega
  obtain ⟨T, hT, hs⟩ := coin_coverage M b hlast hg p hp
  refine ⟨T.image sequence, ?_, ?_⟩
  · intro m hm
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨i, rfl⟩
  · rw [Finset.sum_image (fun i _ j _ h => sequence_strictMono.injective h)]
    have hterm : ∀ i ∈ T, (1 : ℚ) / sequence i = b i / D := by
      intro i hi
      have he : (b i : ℚ) * sequence i = D := by exact_mod_cast hb i (hT i hi)
      have ha : (sequence i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (sequence_pos i))
      have hd : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
      apply (div_eq_div_iff ha hd).mpr
      simpa only [one_mul] using he.symm
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have hsum : (∑ i ∈ T, (b i : ℚ)) = p := by exact_mod_cast hs
    rw [hsum, hpD, mul_div_cancel_right₀ q (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD))]

/--
Resolved true: van Doorn and Kovač constructed, for every `λ ∈ (1, 2)`, a sequence with `a_{n+1} /
a_n ≥ λ` whose finite reciprocal sums contain every rational in an open interval (Bleicher and Erdős
had conjectured the answer no); erdosproblems.com/355 lists the problem as proved. Source: T. F.
Bloom, Erdős Problems, Problem #355, https://www.erdosproblems.com/355 (status PROVED (LEAN));
resolution: W. van Doorn and V. Kovač, Lacunary sequences whose reciprocal sums represent all
rationals in an interval, arXiv:2509.24971 (2025); formal proof github.com/Woett/Lean-files,
ErdosProblem355.lean, yes, for every lacunarity constant λ ∈ (1, 2) (erdosproblems.com/355),
https://arxiv.org/abs/2509.24971.
-/
public theorem lacunaryReciprocalSumsContainRationalInterval_holds :
    lacunaryReciprocalSumsContainRationalInterval := by
  refine ⟨sequence, ⟨sequence_pos, 3 / 2, by norm_num, ?_⟩, 0, 1, by norm_num, ?_⟩
  · intro i
    have h : (3 : ℝ) * sequence i ≤ 2 * sequence (i + 1) := by
      exact_mod_cast (sequence_growth i).1
    linarith
  · intro q hq₀ hq₁
    apply reciprocal_representation q
    · exact_mod_cast hq₀
    · exact_mod_cast hq₁

end MathlibExt.NumberTheory.LacunaryReciprocalSumsRationalsErdosProblem355Wanted
