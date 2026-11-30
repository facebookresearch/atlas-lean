/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Interval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős's construction need not be maximal for bounded pairwise least common multiples

For infinitely many positive integers `N`, the largest subset of `{1, …, N}` containing Erdős's
construction `B_N` and having every pairwise least common multiple at most `N` has size at least
`|B_N| + loc N - 2`. We use the primorial sequence of Chen and Dai: at the `n`th bound we add `n`
even integers to `B_N`. Bertrand's postulate gives space for these integers, and a primorial upper
bound controls the number of logarithms needed to reach `[0, 1)`.

## References

* Yong-Gao Chen and Li-Xia Dai, *Sequences with bounded l.c.m. of each pair of terms, III*,
  Acta Arithmetica 128 (2007), 125–133, Theorem 1 (ii), proof on pp. 130–131,
  https://doi.org/10.4064/aa128-2-3. The proof uses Bertrand's postulate on p. 130.
* Paul Erdős, *Problem*, Mat. Lapok 2 (1951), 233 (the original problem, cited by Chen and Dai).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosConstructionExcessErdosProblem441Wanted

/-- Erdős's construction `B_N`: the integers in `[1, (N/2)^(1/2)]` together with the even integers
in `[(N/2)^(1/2), (2N)^(1/2)]`. -/
def erdosConstruction (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun a => 2 * a ^ 2 ≤ N ∨ (2 ∣ a ∧ a ^ 2 ≤ 2 * N)

/-- `|C_N|`: the largest size of a set `C ⊆ {1, …, N}` that contains Erdős's construction and has
`lcm(a, b) ≤ N` for all `a, b ∈ C`. -/
noncomputable def maxLcmBoundedSupersetSize (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ C : Finset ℕ, erdosConstruction N ⊆ C ∧ C ⊆ Finset.Icc 1 N ∧
    (∀ a ∈ C, ∀ b ∈ C, Nat.lcm a b ≤ N) ∧ C.card = k}

/-- Chen and Dai's `loc x`: the least `r` such that the `r`-fold iterated natural logarithm of `x`
lies in `[0, 1)`. -/
noncomputable def iteratedLogCount (x : ℝ) : ℕ :=
  sInf {r : ℕ | 0 ≤ Real.log^[r] x ∧ Real.log^[r] x < 1}

/-- Erdős Problem 441, Chen and Dai's Theorem 1 (ii): `|C_N| - |B_N| ≥ loc N - 2` for infinitely
many `N`. -/
def erdosConstructionExcessFrequently : Prop :=
  ∃ᶠ N : ℕ in Filter.atTop,
    (erdosConstruction N).card + iteratedLogCount N ≤ maxLcmBoundedSupersetSize N + 2

/-- **Erdős's construction at twice a square.** If `k` is positive, the construction for `2k²`
contains exactly the positive integers at most `k` and the positive even integers at most `2k`. -/
theorem mem_erdosConstruction_two_mul_sq {a k : ℕ} (hk : 0 < k) :
    a ∈ erdosConstruction (2 * k ^ 2) ↔ 1 ≤ a ∧ (a ≤ k ∨ (2 ∣ a ∧ a ≤ 2 * k)) := by
  have hbound : 2 * k ≤ 2 * k ^ 2 := by nlinarith
  have hsq (b : ℕ) : a ^ 2 ≤ b ^ 2 ↔ a ≤ b := sq_le_sq₀ (Nat.zero_le a) (Nat.zero_le b)
  simp only [erdosConstruction, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨ha, _⟩, h | ⟨hd, h⟩⟩
    · exact ⟨ha, Or.inl ((hsq k).mp (by omega))⟩
    · exact ⟨ha, Or.inr ⟨hd, (hsq (2 * k)).mp (by nlinarith)⟩⟩
  · rintro ⟨ha, h | ⟨hd, h⟩⟩
    · exact ⟨⟨ha, by omega⟩, Or.inl (by have := (hsq k).mpr h; omega)⟩
    · exact ⟨⟨ha, h.trans hbound⟩, Or.inr ⟨hd, by have := (hsq (2 * k)).mpr h; nlinarith⟩⟩

/-- **An admissible superset bounds the maximum from below.** A finite set containing Erdős's
construction, included in `{1, …, N}` and with pairwise least common multiples at most `N`, has
cardinality at most `maxLcmBoundedSupersetSize N`. -/
theorem card_le_maxLcmBoundedSupersetSize {N : ℕ} {C : Finset ℕ}
    (hB : erdosConstruction N ⊆ C) (hC : C ⊆ Finset.Icc 1 N)
    (hL : ∀ a ∈ C, ∀ b ∈ C, Nat.lcm a b ≤ N) : C.card ≤ maxLcmBoundedSupersetSize N := by
  unfold maxLcmBoundedSupersetSize
  refine le_csSup ?_ ?_
  · exact ⟨(Finset.Icc 1 N).card, fun _ ⟨A, _, hA, _, hcard⟩ =>
      hcard ▸ Finset.card_le_card hA⟩
  · exact ⟨C, hB, hC, hL, rfl⟩

/-- **Bounding the log count by an iterate below one.** For a nonnegative input `x`, if its `m`th
logarithmic iterate is below one, the first iterate in `[0, 1)` occurs by step `m`. -/
theorem iteratedLogCount_le_of_iterate_log_lt_one {x : ℝ} {m : ℕ} (hx : 0 ≤ x)
    (hm : Real.log^[m] x < 1) : iteratedLogCount x ≤ m := by
  let h : ∃ r : ℕ, Real.log^[r] x < 1 := ⟨m, hm⟩
  have hnonneg : 0 ≤ Real.log^[Nat.find h] x := by
    cases hr : Nat.find h with
    | zero => simpa [hr] using hx
    | succ r =>
      rw [Function.iterate_succ_apply']
      exact Real.log_nonneg (le_of_not_gt (Nat.find_min h (by omega)))
  apply le_trans _ (Nat.find_min' h hm)
  exact Nat.sInf_le ⟨hnonneg, Nat.find_spec h⟩

-- The indices in Chen and Dai's proof start at one; ours start at zero.
private def step : ℕ → ℕ
  | 0 => 2
  | n + 1 => step n + primorial (2 * step n - 1)

private def halfBound (n : ℕ) : ℕ := primorial (2 * step n - 1) - step n

private theorem step_strictMono : StrictMono step :=
  strictMono_nat_of_lt_succ fun n => Nat.lt_add_of_pos_right (primorial_pos (2 * step n - 1))

private theorem add_two_le_step (n : ℕ) : n + 2 ≤ step n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : step n < step n.succ := step_strictMono (Nat.lt_succ_self n)
    change n.succ + 2 ≤ step n.succ
    omega

private theorem step_even (n : ℕ) : 2 ∣ step n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : 2 ≤ 2 * step n - 1 := by have := add_two_le_step n; omega
    exact dvd_add ih (Nat.prime_two.dvd_primorial_iff.mpr h)

private theorem three_mul_step_le_halfBound {n : ℕ} (hn : 0 < n) :
    3 * step n ≤ halfBound n := by
  have hd : 3 ≤ step n := by have := add_two_le_step n; omega
  obtain ⟨p, hp, hdp, hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul (step n) (by omega)
  have hp' : p ≤ 2 * step n - 1 := by
    have hne : p ≠ 2 * step n := fun he => by
      have hdiv : 2 ∣ p := ⟨step n, he⟩
      have := (Nat.dvd_prime hp).mp hdiv
      omega
    omega
  have hsmall : ({2, 3, p} : Finset ℕ) ⊆ Nat.primesLE (2 * step n - 1) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
    · exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_three⟩
    · exact Nat.mem_primesLE.mpr ⟨hp', hp⟩
  have hprod : 6 * p ∣ primorial (2 * step n - 1) := by
    rw [primorial_eq_prod_primesLE]
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q => q) hsmall
    simpa [Finset.prod_insert, show 2 ≠ p by omega, show 3 ≠ p by omega, ← mul_assoc] using h
  have hle := Nat.le_of_dvd (primorial_pos (2 * step n - 1)) hprod
  unfold halfBound
  omega

private theorem two_mul_step_le_halfBound (n : ℕ) : 2 * step n ≤ halfBound n := by
  cases n with
  | zero => decide
  | succ n =>
    exact (Nat.mul_le_mul_right (step n.succ) (by decide : (2 : ℕ) ≤ 3)).trans
      (three_mul_step_le_halfBound (Nat.succ_pos n))

private theorem halfBound_even (n : ℕ) : 2 ∣ halfBound n := by
  have h : 2 ≤ 2 * step n - 1 := by have := add_two_le_step n; omega
  exact Nat.dvd_sub (Nat.prime_two.dvd_primorial_iff.mpr h) (step_even n)

-- Every prime in the cutoff at index j divides each later primorial, so the steps
-- from index j onwards have the same residue modulo that prime.
private theorem prime_dvd_halfBound_add_step {j n p : ℕ} (hjn : j ≤ n) (hp : p.Prime)
    (hpj : p ≤ 2 * step j - 1) : p ∣ halfBound n + step j := by
  have hP (l : ℕ) (hjl : j ≤ l) : p ∣ primorial (2 * step l - 1) :=
    hp.dvd_primorial_iff.mpr (hpj.trans (by have := step_strictMono.monotone hjl; omega))
  have hmod : step j ≡ step n [MOD p] := by
    induction n, hjn using Nat.le_induction with
    | base => exact Nat.ModEq.refl _
    | succ l hjl ih =>
      exact ih.trans (by
        simpa [step] using
          (Nat.modEq_zero_iff_dvd.mpr (hP l hjl)).symm.add_left (step l))
  have heq : halfBound n + step n = primorial (2 * step n - 1) := by
    have := two_mul_step_le_halfBound n
    unfold halfBound at *
    omega
  exact Nat.modEq_zero_iff_dvd.mp ((hmod.add_left (halfBound n)).trans (heq ▸
    Nat.modEq_zero_iff_dvd.mpr (hP n hjn)))

-- A shared divisor gives a product bound on the lcm without using division inequalities.
private theorem mul_lcm_le_mul_of_dvd {d a b : ℕ} (ha : 0 < a) (hda : d ∣ a) (hdb : d ∣ b) :
    d * Nat.lcm a b ≤ a * b := by
  rw [← Nat.gcd_mul_lcm a b]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha) (Nat.dvd_gcd hda hdb))

-- Each member of the baseline divides an even baseline term.
private theorem dvd_even_of_mem_erdosConstruction {a k : ℕ} (hk : 0 < k)
    (ha : a ∈ erdosConstruction (2 * k ^ 2)) : ∃ h ≤ k, 0 < h ∧ a ∣ 2 * h := by
  obtain ⟨ha₀, ha | ⟨⟨h, rfl⟩, hh⟩⟩ := (mem_erdosConstruction_two_mul_sq hk).mp ha
  · exact ⟨a, ha, ha₀, dvd_mul_left _ _⟩
  · exact ⟨h, by omega, by omega, dvd_rfl⟩

private theorem lcm_extra_even_le {n j h : ℕ} (hjn : j ≤ n) (hh : h ≤ halfBound n)
    (hh₀ : 0 < h) : Nat.lcm (2 * (halfBound n + step j)) (2 * h) ≤ 2 * halfBound n ^ 2 := by
  let k := halfBound n
  let r := k - h
  have hr : h + r = k := Nat.add_sub_of_le hh
  have hdk : 2 * step j ≤ k := by
    have := step_strictMono.monotone hjn
    have := two_mul_step_le_halfBound n
    omega
  have ha₀ : 0 < k + step j := by have := add_two_le_step j; omega
  change Nat.lcm (2 * (k + step j)) (2 * h) ≤ 2 * k ^ 2
  rw [Nat.lcm_mul_left]
  by_cases hd : step j ≤ r
  · have hmul : (k + step j) * h ≤ (k + r) * h :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_left hd k)
    have hsq : (k + r) * h + r ^ 2 = k ^ 2 := by rw [← hr]; ring
    have hlcm := Nat.lcm_le_mul ha₀ hh₀
    omega
  · have hd₀ : 0 < step j + r := by have := add_two_le_step j; omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := step j + r) (by
      have := add_two_le_step j; omega)
    have hpj : p ≤ 2 * step j - 1 := by
      have hp_le := Nat.le_of_dvd hd₀ hpd
      omega
    have hpa : p ∣ k + step j := prime_dvd_halfBound_add_step hjn hp hpj
    have hpb : p ∣ h := by
      have hsub := Nat.dvd_sub hpa hpd
      rwa [show k + step j - (step j + r) = h by omega] at hsub
    calc
      2 * Nat.lcm (k + step j) h ≤ p * Nat.lcm (k + step j) h :=
        Nat.mul_le_mul_right _ hp.two_le
      _ ≤ (k + step j) * h := mul_lcm_le_mul_of_dvd ha₀ hpa hpb
      _ ≤ (2 * k) * k := Nat.mul_le_mul (by omega) hh
      _ = 2 * k ^ 2 := by ring

private theorem lcm_extra_extra_le {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    Nat.lcm (2 * (halfBound n + step i)) (2 * (halfBound n + step j)) ≤ 2 * halfBound n ^ 2 := by
  by_cases hn : n = 0
  · obtain rfl : n = 0 := hn
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    decide
  let k := halfBound n
  have hdi : 3 * step i ≤ k :=
    (Nat.mul_le_mul_left _ (step_strictMono.monotone hi)).trans
      (three_mul_step_le_halfBound (by omega))
  have hdj : 3 * step j ≤ k :=
    (Nat.mul_le_mul_left _ (step_strictMono.monotone hj)).trans
      (three_mul_step_le_halfBound (by omega))
  have hprod : (k + step i) * (k + step j) ≤ 2 * k ^ 2 := by
    have h := Nat.mul_le_mul (show 3 * (k + step i) ≤ 4 * k by omega)
      (show 3 * (k + step j) ≤ 4 * k by omega)
    nlinarith
  have hpos : 0 < k + step i := by have := add_two_le_step i; omega
  rw [Nat.lcm_mul_left]
  exact (mul_lcm_le_mul_of_dvd hpos (dvd_add (halfBound_even n) (step_even i))
    (dvd_add (halfBound_even n) (step_even j))).trans hprod

private def extras (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).image fun j => 2 * (halfBound n + step j)

private theorem card_add_le_max (n : ℕ) :
    (erdosConstruction (2 * halfBound n ^ 2)).card + (n + 1) ≤
      maxLcmBoundedSupersetSize (2 * halfBound n ^ 2) := by
  let k := halfBound n
  have hk : 0 < k := by have := two_mul_step_le_halfBound n; have := add_two_le_step n; omega
  let B := erdosConstruction (2 * k ^ 2)
  let C := B ∪ extras n
  have hB : B ⊆ C := Finset.subset_union_left
  have hmono {a b u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hau : a ∣ u) (hbv : b ∣ v) :
      Nat.lcm a b ≤ Nat.lcm u v :=
    Nat.le_of_dvd (Nat.lcm_pos hu hv)
      (Nat.lcm_dvd (hau.trans (Nat.dvd_lcm_left u v)) (hbv.trans (Nat.dvd_lcm_right u v)))
  have hextra (a b : ℕ) (ha : a ∈ extras n) (hb : b ∈ B) : Nat.lcm a b ≤ 2 * k ^ 2 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, hj₀, hdⱼ⟩ := dvd_even_of_mem_erdosConstruction hk hb
    exact (hmono (by omega) (by omega) dvd_rfl hdⱼ).trans
      (lcm_extra_even_le (by simpa using hi) hj hj₀)
  have hL (a : ℕ) (ha : a ∈ C) (b : ℕ) (hb : b ∈ C) : Nat.lcm a b ≤ 2 * k ^ 2 := by
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨i, hi, hi₀, hdᵢ⟩ := dvd_even_of_mem_erdosConstruction hk ha
      obtain ⟨j, hj, hj₀, hdⱼ⟩ := dvd_even_of_mem_erdosConstruction hk hb
      calc
        Nat.lcm a b ≤ Nat.lcm (2 * i) (2 * j) := hmono (by omega) (by omega) hdᵢ hdⱼ
        _ = 2 * Nat.lcm i j := Nat.lcm_mul_left ..
        _ ≤ 2 * k ^ 2 := Nat.mul_le_mul_left _ <| (Nat.lcm_le_mul hi₀ hj₀).trans
          (by simpa [pow_two] using Nat.mul_le_mul hi hj)
    · rw [Nat.lcm_comm]
      exact hextra b a hb ha
    · exact hextra a b ha hb
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      exact lcm_extra_extra_le (by simpa using hi) (by simpa using hj)
  have hC : C ⊆ Finset.Icc 1 (2 * k ^ 2) := by
    intro a ha
    refine Finset.mem_Icc.mpr ⟨?_, by simpa using hL a ha a ha⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact ((mem_erdosConstruction_two_mul_sq hk).mp ha).1
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      omega
  have hdis : Disjoint B (extras n) := by
    refine Finset.disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    have h := ((mem_erdosConstruction_two_mul_sq hk).mp ha).2
    have := add_two_le_step j
    omega
  have hinj : Function.Injective (fun j => 2 * (k + step j)) :=
    (show StrictMono (fun j => 2 * (k + step j)) from fun i j hij => by
      change 2 * (k + step i) < 2 * (k + step j)
      have := step_strictMono hij
      omega).injective
  have hcard : (extras n).card = n + 1 := by
    rw [extras, Finset.card_image_of_injective _ hinj, Finset.card_range]
  simpa only [C, Finset.card_union_of_disjoint hdis, hcard] using
    card_le_maxLcmBoundedSupersetSize hB hC hL

private theorem log_step_succ_le (n : ℕ) : Real.log (step (n + 1)) ≤ 3 * step n := by
  let d := step n
  have hd : 2 ≤ d := by have := add_two_le_step n; omega
  have hdP : d ≤ primorial (2 * d - 1) := by
    have := two_mul_step_le_halfBound n
    change 2 * d ≤ primorial (2 * d - 1) - d at this
    omega
  have hstep : step (n + 1) ≤ 4 ^ (2 * d) := by
    calc
      step (n + 1) = d + primorial (2 * d - 1) := rfl
      _ ≤ 2 * (4 ^ (2 * d - 1)) := by have := primorial_le_four_pow (2 * d - 1); omega
      _ ≤ 4 ^ (2 * d - 1 + 1) := by rw [pow_succ]; omega
      _ = 4 ^ (2 * d) := by congr 1; omega
  have hpos : (0 : ℝ) < step (n + 1) := by exact_mod_cast (show 0 < step (n + 1) by
    have := add_two_le_step (n + 1); omega)
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  calc
    Real.log (step (n + 1)) ≤ Real.log ((4 : ℝ) ^ (2 * d)) :=
      Real.log_le_log hpos (by exact_mod_cast hstep)
    _ = (2 * d : ℝ) * Real.log 4 := by rw [Real.log_pow]; push_cast; ring
    _ ≤ 3 * step n := by
      have h := mul_le_mul_of_nonneg_left hlog4 (show (0 : ℝ) ≤ 2 * d by positivity)
      dsimp [d] at h
      linarith

private theorem log_bound_le (n : ℕ) : Real.log ((2 * halfBound n ^ 2 : ℕ) : ℝ) ≤ 7 * step n := by
  have hk : 0 < halfBound n := by
    have := two_mul_step_le_halfBound n
    have := add_two_le_step n
    omega
  have hle : halfBound n ≤ step (n + 1) := by simp only [halfBound, step]; omega
  have hlog : Real.log (halfBound n) ≤ 3 * step n :=
    (Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast hle)).trans (log_step_succ_le n)
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hd : (1 : ℝ) ≤ step n := by
    exact_mod_cast (show 1 ≤ step n by have := add_two_le_step n; omega)
  change Real.log 2 + 2 * Real.log (halfBound n) ≤ 7 * step n
  linarith [Real.log_two_lt_d9]

private theorem log_scaled_step_succ_le (n : ℕ) : Real.log (7 * step (n + 1)) ≤ 7 * step n := by
  have hd : (2 : ℝ) ≤ step n := by exact_mod_cast add_two_le_step n |>.trans' (Nat.le_add_left 2 n)
  have hpos : (0 : ℝ) < step (n + 1) := by
    exact_mod_cast (show 0 < step (n + 1) by have := add_two_le_step (n + 1); omega)
  rw [Real.log_mul (by norm_num) hpos.ne']
  linarith [log_step_succ_le n, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 by norm_num)]

private theorem log_fourteen_lt_exp_one : Real.log 14 < Real.exp 1 := by
  rw [show (14 : ℝ) = 2 ^ 4 * (7 / 8) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 8 by norm_num)
  linarith [Real.log_two_lt_d9, Real.exp_one_gt_d9]

private theorem iteratedLogCount_bound (n : ℕ) :
    iteratedLogCount ((2 * halfBound n ^ 2 : ℕ) : ℝ) ≤ n + 3 := by
  let x : ℝ := ((2 * halfBound n ^ 2 : ℕ) : ℝ)
  by_contra! h
  have hge (m : ℕ) (hm : m ≤ n + 3) : 1 ≤ Real.log^[m] x := by
    by_contra! hlt
    have hcount := iteratedLogCount_le_of_iterate_log_lt_one (by positivity : 0 ≤ x) hlt
    exact (not_le_of_gt h) (hcount.trans hm)
  have hiter (m : ℕ) (hm : m ≤ n) : Real.log^[m + 1] x ≤ 7 * step (n - m) := by
    induction m with
    | zero => simpa [x] using log_bound_le n
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hj : n - m = n - (m + 1) + 1 := by omega
      calc
        Real.log (Real.log^[m + 1] x) ≤ Real.log (7 * step (n - m)) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (hge (m + 1) (by omega))) (ih (by omega))
        _ ≤ 7 * step (n - (m + 1)) := by rw [hj]; exact log_scaled_step_succ_le _
  have h₁ : Real.log^[n + 1] x ≤ 14 := calc
    Real.log^[n + 1] x ≤ 7 * step (n - n) := hiter n le_rfl
    _ = 14 := by norm_num [step]
  have h₂ : Real.log^[n + 2] x < Real.exp 1 := by
    rw [show n + 2 = (n + 1) + 1 by omega, Function.iterate_succ_apply']
    exact (Real.log_le_log (lt_of_lt_of_le zero_lt_one (hge (n + 1) (by omega))) h₁).trans_lt
      log_fourteen_lt_exp_one
  have h₃ : Real.log^[n + 3] x < 1 := by
    rw [show n + 3 = (n + 2) + 1 by omega, Function.iterate_succ_apply']
    exact (Real.log_lt_iff_lt_exp (lt_of_lt_of_le zero_lt_one (hge (n + 2) (by omega)))).mpr h₂
  exact (not_lt_of_ge (hge (n + 3) le_rfl)) h₃

/--
Resolved true: Chen and Dai proved (Theorem 1 (ii)) that `R₁(x) ≥ loc x - 2` for infinitely many
positive integers `x`, where `|C_x| = |B_x| + R₁(x)`, `B_x` is Erdős's construction, `C_x` is a set
of positive integers with the least common multiple of each pair of terms at most `x`, `B_x ⊆ C_x`
and `|C_x|` largest, and `loc x` is the nonnegative integer `r` with `0 ≤ log log ⋯ log x < 1` (`r`
logarithms); erdosproblems.com/441 cites this result for the second question and lists the problem
as disproved. Source: T. F. Bloom, Erdős Problems, Problem #441, https://www.erdosproblems.com/441
(status DISPROVED (LEAN)); resolution: Y.-G. Chen and L.-X. Dai, Sequences with bounded l.c.m. of
each pair of terms, III, Acta Arith. 128 (2007), 125-133, Theorem 1 (ii): R₁(x) ≥ loc x - 2 for
infinitely many positive integers x, https://doi.org/10.4064/aa128-2-3.
-/
theorem erdosConstructionExcessFrequently_holds : erdosConstructionExcessFrequently := by
  rw [erdosConstructionExcessFrequently, Filter.frequently_atTop]
  intro n
  refine ⟨2 * halfBound n ^ 2, ?_, ?_⟩
  · have := add_two_le_step n
    have := two_mul_step_le_halfBound n
    nlinarith
  · have := card_add_le_max n
    have := iteratedLogCount_bound n
    omega

end MathlibExt.NumberTheory.ErdosConstructionExcessErdosProblem441Wanted
