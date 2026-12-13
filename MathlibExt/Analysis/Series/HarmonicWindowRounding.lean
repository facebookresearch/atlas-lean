/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith

/-!
# Rounding a real target to a harmonic window

After a starting index is fixed, consecutive block sums have strictly positive, decreasing
gaps. Midpoints between them determine a nearest block width, with ties resolved toward the
shorter window. Starting later shifts each midpoint down.
-/

public section

open Set Filter Topology

namespace Real

private abbrev block (n k : ℕ) : ℝ := (harmonic (n + k) : ℝ) - harmonic n
private noncomputable abbrev step (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
private noncomputable abbrev mid (n k : ℕ) : ℝ := (block n k + block n (k + 1)) / 2

private lemma block_zero (n : ℕ) : block n 0 = 0 := by simp [block]

private lemma block_succ (n k : ℕ) : block n (k + 1) = block n k + step (n + k) := by
  simp only [block, step, ← Nat.add_assoc, harmonic_succ, Rat.cast_add, Rat.cast_inv,
    Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
  ring

private lemma step_anti : Antitone step := fun i j hij ↦ inv_anti₀ (by positivity : 0 < (i : ℝ) + 1)
  (by exact_mod_cast Nat.add_le_add_right hij 1)

private lemma grow (n : ℕ) : Monotone (block n) := by
  apply monotone_nat_of_le_succ; intro j; rw [block_succ]; exact le_add_of_nonneg_right (by
    dsimp [step]; positivity)

private lemma shrink {n m : ℕ} (h : n ≤ m) (k : ℕ) : block m k ≤ block n k := by
  induction k with
  | zero => rw [block_zero, block_zero]
  | succ k ih =>
    rw [block_succ, block_succ]
    exact add_le_add ih (step_anti (Nat.add_le_add_right h k))

private lemma crosses (n : ℕ) (y : ℝ) : ∃ k, y ≤ mid n k := by
  have ht : Tendsto (fun j : ℕ ↦ (harmonic j : ℝ)) atTop atTop := by
    simpa [harmonic, one_div] using tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨j, hj⟩ := (ht.eventually_ge_atTop (y + harmonic n)).exists
  have hh : (harmonic j : ℝ) ≤ harmonic (n + j) := by
    have h := grow 0 (Nat.le_add_left j n)
    simpa [block, harmonic_zero] using h
  have hB : y ≤ block n j := by dsimp [block]; linarith
  exact ⟨j, by dsimp [mid]; linarith [grow n (Nat.le_succ j)]⟩

/-- **Rounding to a harmonic window by its first upper midpoint.**
For a starting index $n$ and real target $y$, let $B_n(k)=H_{n+k}-H_n$, where $H_0=0$ and
$H_n$ is the $n$th harmonic number. The selected width is the least nonnegative integer $k$
for which $y\le (B_n(k)+B_n(k+1))/2$.

Source: defined here. Jiří Lebl, *Basic Analysis I*, v6.3, §2.5, Exercise 2.5.12, p. 98,
https://www.jirka.org/ra/, considers fixed-width harmonic increments, not rounding targets. -/
noncomputable def harmonicWindowWidth (n : ℕ) (y : ℝ) : ℕ := Nat.find (crosses n y)

private lemma chosen (n : ℕ) (y : ℝ) : y ≤ mid n (harmonicWindowWidth n y) :=
  Nat.find_spec (crosses n y)

private lemma before {n j : ℕ} {y : ℝ} (hj : j < harmonicWindowWidth n y) : mid n j < y :=
  lt_of_not_ge (Nat.find_min (crosses n y) hj)

/-- **Cutoff for a harmonic window rounded toward the shorter width at a tie.**
Fix a start $n$, target $y\in\mathbb R$, and width $k$. The selected width is at most $k$
exactly when $y$ is no larger than the midpoint of $H_{n+k}-H_n$ and $H_{n+k+1}-H_n$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §2.5, Exercise 2.5.12, p. 98,
https://www.jirka.org/ra/, asks about fixed-width increments, not rounding cutoffs. -/
theorem harmonicWindowWidth_le_iff (n : ℕ) (y : ℝ) (k : ℕ) : harmonicWindowWidth n y ≤ k ↔
    y ≤ (((harmonic (n + k) : ℝ) - harmonic n) +
      ((harmonic (n + (k + 1)) : ℝ) - harmonic n)) / 2 := by
  constructor
  · intro h
    have h₁ := grow n h
    have h₂ := grow n (Nat.succ_le_succ h)
    exact (chosen n y).trans (div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num))
  · exact Nat.find_min' (crosses n y)

/-- **Nearest harmonic window widths are monotone in both starting index and target.**
Increasing either the start $n$ or the real target $y$, without decreasing the other, cannot
decrease the selected width. For each $n,y$ the selected block sum is at least as close to
$y$ as any other block sum starting after $H_n$, in absolute value.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §2.5, Exercise 2.5.12, p. 98,
https://www.jirka.org/ra/, asks about the limit with the width fixed, not selection of a
nearest width depending on the target. -/
theorem harmonicWindowWidth_monotone_and_nearest :
    Monotone (fun p : ℕ × ℝ ↦ harmonicWindowWidth p.1 p.2) ∧
    ∀ n y k, |((harmonic (n + harmonicWindowWidth n y) : ℝ) - harmonic n) - y| ≤
      |((harmonic (n + k) : ℝ) - harmonic n) - y| := by
  constructor
  · intro p q hpq
    apply Nat.find_min' (crosses p.1 p.2)
    exact hpq.2.trans ((chosen q.1 q.2).trans (by
      dsimp only [mid]; gcongr <;> apply shrink hpq.1))
  · intro n y k
    let j := harmonicWindowWidth n y
    change |block n j - y| ≤ |block n k - y|
    rcases lt_trichotomy k j with hk | he | hk
    · obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hmid := before (n := n) (y := y) (show l < j by omega)
      change (block n l + block n (l + 1)) / 2 < y at hmid
      rw [show l + 1 = j from hl.symm] at hmid
      have hkl := grow n (show k ≤ l by omega)
      have hkj := grow n hk.le
      exact abs_le.mpr ⟨by linarith [neg_le_abs (block n k - y)],
        by linarith [neg_le_abs (block n k - y)]⟩
    · rw [he]
    · have hmid := chosen n y
      change y ≤ (block n j + block n (j + 1)) / 2 at hmid
      have hnext := grow n (show j + 1 ≤ k by omega)
      have hjk := grow n hk.le
      exact abs_le.mpr ⟨by linarith [le_abs_self (block n k - y)],
        by linarith [le_abs_self (block n k - y)]⟩

/-- **The sharp uniform rounding radius of harmonic windows after a given start.**
Fix $n\ge0$. Among real numbers $R$ such that every $y\ge0$ is within $R$ of some
$H_{n+k}-H_n$ with $k\ge0$, the least is $1/(2(n+1))$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §2.5, Exercise 2.5.12, p. 98,
https://www.jirka.org/ra/, requests vanishing increments at each fixed width, rather than an
optimal approximation bound uniform over all nonnegative targets. -/
theorem isLeast_harmonic_window_radius (n : ℕ) :
    IsLeast {R : ℝ | ∀ y ≥ 0, ∃ k : ℕ, |((harmonic (n + k) : ℝ) - harmonic n) - y| ≤ R}
      (1 / (2 * ((n : ℝ) + 1))) := by
  have hs : 0 < step n := by dsimp [step]; positivity
  have he : 1 / (2 * ((n : ℝ) + 1)) = step n / 2 := by
    simp [step, div_eq_mul_inv, mul_comm]
  rw [he]
  constructor
  · intro y hy
    let j := harmonicWindowWidth n y
    refine ⟨j, abs_le.mpr ⟨?_, ?_⟩⟩
    · have h := chosen n y
      change y ≤ (block n j + block n (j + 1)) / 2 at h
      rw [block_succ] at h
      change -(step n / 2) ≤ block n j - y
      linarith [step_anti (Nat.le_add_right n j)]
    · change block n j - y ≤ step n / 2
      rcases Nat.eq_zero_or_pos j with hj | hj
      · rw [hj, block_zero]; linarith
      · obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
        have h := before (n := n) (y := y) (show l < j by omega)
        change (block n l + block n (l + 1)) / 2 < y at h
        rw [block_succ] at h
        rw [hl, block_succ]
        linarith [step_anti (Nat.le_add_right n l)]
  · intro R hR
    obtain ⟨k, hk⟩ := hR (step n / 2) (by positivity)
    change |block n k - step n / 2| ≤ R at hk
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, block_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hk
      exact hk
    · have h1 := grow n (show 1 ≤ k by omega)
      rw [show block n 1 = step n by simpa [block_zero] using block_succ n 0] at h1
      linarith [le_abs_self (block n k - step n / 2)]

end Real
