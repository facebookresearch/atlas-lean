/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A flat setup fee in a divisional quantity market -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DivisionEntryMultiplicity

/-- **Parent profit when divisions compete separately.** Two parents establish
integer numbers of divisions, possibly zero. Take the normalized linear Cournot
continuation as given: at total count $N$, a division earns $1/(N+1)²$ before its
setup cost $c$. A parent retaining $j$ divisions against $m$ rival divisions collects
their combined operating profit and pays the setup fee on every division it opens.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
actions. The divisional entry stage and its continuation are specified here. -/
def profit (c : ℝ) (j m : ℕ) := (j : ℝ) / ((j : ℝ) + m + 1) ^ 2 - c * j

/-- **One entry fee can sustain arbitrarily long blocks of symmetric division counts.**
For any positive symmetric count $k$, both parents prefer keeping their divisions
to every other count exactly when neither dropping nor adding one is profitable.
The setup fee must lie between $(k+1)/((2k+1)²(2k+2)²)$ and
$(3k+1)/((2k+1)²(2k)²)$. For every requested block length there is a single
strictly positive fee supporting all counts in a consecutive block of that length.
The rival count is held fixed in deviation comparisons, not in comparisons between
different equilibria.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, specifies the
unilateral comparison. The fee intervals and coexistence result are proved here. -/
theorem blocks :
    let eq := fun c k => ∀ j, profit c j k≤profit c k k
    let L := fun k : ℝ => (k + 1) / ((2 * k + 1) ^ 2 * (2 * k + 2) ^ 2)
    let U := fun k : ℝ => (3 * k + 1) / ((2 * k + 1) ^ 2 * (2 * k) ^ 2)
    (∀ k : ℕ, 0<k → ∀ c, eq c k ↔ L k≤c ∧ c≤U k) ∧
      ∀ n : ℕ,∃ c>0,∃ base : ℕ, 0<base ∧ ∀ i≤n, eq c (base + i) := by
  intro eq L U
  have criterion (k : ℕ) (pk : 0<k) c : eq c k ↔ L k≤c ∧ c≤U k := by
    let K : ℝ := k; have kp : 0<K := by dsimp [K]; exact_mod_cast pk
    let A := (2 * K + 1) ^ 2; let den := fun j : ℝ => A * (j + K + 1) ^ 2
    let top := fun j : ℝ => (K + 1) ^ 2 - K * j
    have dp (j : ℕ) : 0<den j := by dsimp [den, A]; positivity
    have diff (j : ℕ) : (profit c k k - profit c j k) * den j=(K - j) * (top j - c * den j) := by
      dsimp [profit, top, den, A, K]; field_simp; ring
    have Apos : 0<A := by dsimp [A]; positivity
    have left : L k=(K + 1) / den (K + 1) := by dsimp [L, den, A, K]; ring_nf
    have right : U k=(3 * K + 1) / den (K - 1) := by dsimp [U, den, A, K]; ring_nf
    have dl : 0<den (K + 1) := by dsimp [den]; positivity
    have dr : 0<den (K - 1) := by dsimp [den]; rw [show K - 1 + K + 1=2 * K by ring]; positivity
    rw [left, right, div_le_iff₀ dl, le_div_iff₀ dr]
    constructor
    · intro stable; have up := mul_nonneg (sub_nonneg.mpr (stable (k + 1))) (dp (k + 1)).le
      have down := mul_nonneg (sub_nonneg.mpr (stable (k - 1))) (dp (k - 1)).le
      rw [diff] at up down; rw [Nat.cast_add, Nat.cast_one] at up
      rw [Nat.cast_sub pk, Nat.cast_one] at down; change K + 1≤_ ∧ _≤3 * K + 1
      change 0≤(K - (K + 1)) * (top (K + 1) - c * den (K + 1)) at up
      change 0≤(K - (K - 1)) * (top (K - 1) - c * den (K - 1)) at down
      dsimp only [top] at up down; constructor <;> nlinarith only [up, down]
    · rintro ⟨lo, hi⟩ j
      have cp : 0≤c := by by_contra! no; nlinarith only [lo, kp, mul_neg_of_neg_of_pos no dl]
      have monot x y (xp : 0≤x + K + 1) (h : x≤y) : den x≤den y := by
        dsimp [den]; apply mul_le_mul_of_nonneg_left _ Apos.le
        exact pow_le_pow_left₀ xp (by linarith) 2
      apply sub_nonneg.mp; apply nonneg_of_mul_nonneg_left (b := den j) _ (dp j); rw [diff]
      rcases lt_trichotomy j k with l|same|h
      · have ck : (j : ℝ)≤K - 1 := by dsimp [K]; exact_mod_cast (show (j:ℤ)≤(k:ℤ) - 1 by omega)
        have bd := mul_le_mul_of_nonneg_left (monot j (K - 1) (by positivity) ck) cp
        apply mul_nonneg (by linarith)
        dsimp [top]; nlinarith only [hi, bd, mul_nonneg kp.le (sub_nonneg.mpr ck)]
      · subst j; change 0≤(K - K) * _; simp
      · have ck : K + 1≤(j : ℝ) := by dsimp [K]; exact_mod_cast (show k + 1≤j by omega)
        have bd := mul_le_mul_of_nonneg_left (monot (K + 1) j (by positivity) ck) cp
        apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
        dsimp [top]; nlinarith only [lo, bd, mul_nonneg kp.le (sub_nonneg.mpr ck)]
  refine ⟨criterion, ?_⟩; intro n; let t : ℝ := (n : ℝ) + 1
  have tp : 0<t := by dsimp [t]; positivity
  refine ⟨1 / (300000 * t ^ 3), by positivity, 32 * (n + 1), by omega, ?_⟩; intro i small
  let k := 32 * (n + 1) + i; apply (criterion k (by dsimp [k]; omega) _).2
  have lo : 32 * t≤(k : ℝ) := by dsimp [k, t]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) i]
  have hi : (k : ℝ)≤33 * t := by
    dsimp [k, t]; push_cast; linarith only [(Nat.cast_le.mpr small : (i : ℝ)≤n)]
  have t1 : 1≤t := by dsimp [t]; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have kp : 0<(k : ℝ) := by linarith only [lo, tp]
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc ((k : ℝ) + 1) * (300000 * t ^ 3) ≤ (34 * t) * (300000 * t ^ 3) := by gcongr; linarith
         _ ≤ (64 * t) ^ 2 * (64 * t) ^ 2 := by nlinarith only [pow_nonneg tp.le 4]
         _ ≤ 1 * ((2 * (k : ℝ) + 1) ^ 2 * (2 * k + 2) ^ 2) := by
           rw [one_mul]; gcongr ( ?_ ^ 2 ) * ( ?_ ^ 2 ) <;> linarith
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc 1 * ((2 * (k : ℝ) + 1) ^ 2 * (2 * k) ^ 2) ≤ (67 * t) ^ 2 * (67 * t) ^ 2 := by
           rw [one_mul]; gcongr ( ?_ ^ 2 ) * ( ?_ ^ 2 ) <;> linarith
         _ ≤ (96 * t) * (300000 * t ^ 3) := by nlinarith only [pow_nonneg tp.le 4]
         _ ≤ (3 * (k : ℝ) + 1) * (300000 * t ^ 3) := by gcongr; linarith

end MathlibExt.GameTheory.DivisionEntryMultiplicity
