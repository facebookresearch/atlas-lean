/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Balanced gains on an open chain of matched pairs -/

@[expose] public section
namespace MathlibExt.GameTheory.ChainMarketBalance

/-- **Balanced buyer shares on a homogeneous assignment chain.** There are $n$ matched
pairs, each with joint value $v$. Buyer $i$ can instead approach the seller one position
to the right for joint value $w$; a seller's alternative comes from the buyer on the
left. Split $v$ into buyer share $x_i$ and seller share $v-x_i$. An unavailable or
negative outside option is worth zero. The endpoint entries $x_0=w$, $x_{n+1}=v-w$ are
bookkeeping values giving exactly zero for the missing alternatives. At each real pair,
the buyer's and seller's gains over their respective alternatives must be equal.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 17.5.3, p. 306, defines the two
excesses. The open chain and its boundary equations are specified here. -/
def balanced (n : ℕ) (v w : ℝ) (x : ℕ → ℝ) := x 0=w ∧ x (n + 1)=v - w ∧
  ∀ i < n, 2 * x (i + 1)=v + max 0 (x (i + 2) - (v - w)) - max 0 (w - x i)

/-- **The outside value must exceed half the matched value to tilt the split.** Assume
$n≥1$ and $0≤w≤v$. The balanced interior shares are unique. Up to $w=v/2$ every pair
splits equally. Above it, buyers' shares lie on the straight line from $w$ at position
zero to $v-w$ at position $n+1$. They fall by $(2w-v)/(n+1)$ per step. The unique split
is individually rational, and every possible cross pair covers its outside trade value.
Entries beyond the boundary readings are unrestricted. At the threshold both descriptions
agree, including with a single matched pair.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 17.5.3, p. 306, describes balanced
outcomes of an assignment market. The chain solution and its uniqueness are proved here. -/
theorem shares (n : ℕ) (live : 0 < n) (v w : ℝ) (out : 0 ≤ w) (efficient : w ≤ v) :
    let d := max 0 (2 * w - v) / ((n : ℝ) + 1)
    let b := fun j : ℕ => if j=0 then w else if j=n + 1 then v - w else
      (if 2 * w ≤ v then v / 2 else w - j * d)
    balanced n v w b ∧ (∀ x, balanced n v w x ↔ ∀ j ≤ n + 1, x j=b j) ∧
      (∀ i < n, b (i + 1) ∈ Set.Icc 0 v) ∧ (∀ i, i + 1 < n → b (i + 1) + v - b (i + 2) ≥ w) ∧
      (1 < n → (b 1=b n ↔ 2 * w ≤ v)) := by
  intro d b
  have den : 0 < (n : ℝ) + 1 := by positivity
  have bounds : b 0=w ∧ b (n + 1)=v - w := by simp [b]
  have internal j (pos : 0 < j) (endJ : j ≤ n) : b j=(if 2 * w ≤ v then v / 2 else w - j * d) := by
    dsimp [b]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have step := div_mul_cancel₀ (max 0 (2 * w - v)) den.ne'; change d * ((n : ℝ) + 1)=_ at step
  have dn : 0 ≤ d := div_nonneg (le_max_left ..) den.le
  have active (h : v < 2 * w) j (hj : j ≤ n + 1) : b j=w - j * d := by
    rw [max_eq_right (by linarith)] at step
    by_cases z : j=0
    · simp [z, bounds.1]
    · by_cases e : j=n + 1
      · rw [e, bounds.2]; push_cast; linarith only [step]
      · rw [internal j (by omega) (by omega), ite_eq_right h.not_ge]
  have hold : balanced n v w b := by
    refine ⟨bounds.1, bounds.2, ?_⟩; intro i hi
    rcases le_or_gt (2 * w) v with low|high
    · have mid j (p : 0 < j) (k : j ≤ n) : b j=v / 2 := by rw [internal j p k, ite_eq_left low]
      have left : w ≤ b i := by
        by_cases eq : i=0
        · simp [eq, bounds.1]
        · rw [mid i (by omega) hi.le]; linarith
      have right : b (i + 2) ≤ v - w := by
        by_cases eq : i + 2=n + 1
        · rw [eq, bounds.2]
        · rw [mid _ (by omega) (by omega)]; linarith
      rw [mid _ (by omega) (by omega), max_eq_left (sub_nonpos.mpr right),
        max_eq_left (sub_nonpos.mpr left)]; ring
    · rw [active high i (by omega), active high (i + 1) (by omega), active high (i + 2) (by omega)]
      have e := active high (n + 1) le_rfl; rw [bounds.2] at e; push_cast at e ⊢
      have lim : (i : ℝ) + 2 ≤ n + 1 := by exact_mod_cast (by omega : i + 2 ≤ n + 1)
      rw [max_eq_right (by nlinarith only [e, mul_le_mul_of_nonneg_right lim dn]),
        max_eq_right (by nlinarith only [mul_nonneg (Nat.cast_nonneg i) dn])]; ring
  have unique x y (X : balanced n v w x) (Y : balanced n v w y) j (hj : j ≤ n + 1) : x j ≤ y j := by
    let gap := fun i => x i - y i
    obtain ⟨k, mem, mx⟩ := Finset.exists_max_image (Finset.range (n + 2)) gap (by simp)
    have M i (h : i ≤ n + 1) := mx i (Finset.mem_range.mpr (by omega))
    by_contra! bad; have pos : 0 < gap k := (sub_pos.mpr bad).trans_le (M j hj)
    have witness : ∃ i, i ≤ n + 1 ∧ gap i=gap k :=
      ⟨k, by have z := Finset.mem_range.mp mem; omega, rfl⟩
    let t := Nat.find witness; obtain ⟨tn, eq⟩ := Nat.find_spec witness
    change t ≤ n + 1 at tn; change gap t=gap k at eq
    have ends : gap 0=0 ∧ gap (n + 1)=0 := by simp [gap, X.1, Y.1, X.2.1, Y.2.1]
    have tt : 0 < t ∧ t ≤ n := by constructor <;> by_contra! h <;> grind
    let i := t - 1; have it : i + 1=t := by dsimp [i]; omega
    have prev : gap i < gap k := lt_of_le_of_ne (M i (by omega)) (fun h => by
      have s := Nat.find_min' witness (show i ≤ n + 1 ∧ gap i=gap k from ⟨by omega, h⟩); omega)
    have next := M (i + 2) (by omega)
    have q := X.2.2 i (by omega); have r := Y.2.2 i (by omega)
    have absR : max 0 (x (i + 2) - (v - w)) - max 0 (y (i + 2) - (v - w)) ≤ gap k := by
      dsimp [gap] at next pos ⊢; grind
    have absL : max 0 (w - y i) - max 0 (w - x i) < gap k := by
      change x i - y i < gap k at prev
      rcases le_total 0 (w - y i) with h | h
      · rw [max_eq_right h]; have m := le_max_right 0 (w - x i); linarith only [m, prev]
      · rw [max_eq_left h]; linarith only [le_max_left 0 (w - x i), pos]
    rw [it] at q r; dsimp [gap] at eq absR absL; linarith only [eq, q, r, absR, absL]
  refine ⟨hold, ?_, ?_, ?_, ?_⟩
  · intro x; constructor
    · intro h j hj; exact le_antisymm (unique x b h hold j hj) (unique b x hold h j hj)
    · intro h; refine ⟨(h 0 (by omega)).trans hold.1, (h _ le_rfl).trans hold.2.1, ?_⟩
      intro i hi; rw [h i (by omega), h (i + 1) (by omega), h (i + 2) (by omega)]
      exact hold.2.2 i hi
  · intro i hi; rw [internal _ (by omega) (by omega)]; split_ifs with l
    · constructor <;> linarith
    · have e := active (lt_of_not_ge l) (n + 1) le_rfl; rw [bounds.2] at e; push_cast at e ⊢
      have p : (i : ℝ) + 1 ≤ n + 1 := by exact_mod_cast (by omega : i + 1 ≤ n + 1)
      have nz := mul_nonneg (show 0 ≤ (i : ℝ) + 1 by positivity) dn
      constructor <;> nlinarith only [e, mul_le_mul_of_nonneg_right p dn, nz, efficient, out]
  · intro i hi; rw [internal (i + 1) (by omega) (by omega), internal (i + 2) (by omega) (by omega)]
    split_ifs <;> push_cast <;> linarith
  · intro two; rw [internal 1 (by omega) live, internal n live le_rfl]; split_ifs with l
    · simp [l]
    · have pd : 0 < d := div_pos (by rw [max_eq_right (by linarith)]; linarith) den
      have en : (1 : ℝ) < n := by exact_mod_cast two
      constructor
      · intro h; norm_num at h; nlinarith only [h, mul_pos (sub_pos.mpr en) pd]
      · intro h; exact (l h).elim

end MathlibExt.GameTheory.ChainMarketBalance
