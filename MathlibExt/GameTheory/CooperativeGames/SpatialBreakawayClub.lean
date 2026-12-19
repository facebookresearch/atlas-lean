/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Which local club can first afford to break away? -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SpatialBreakawayClub
open Finset

/-- **Travel and setup bill for a departing group.** For addresses $p_i$ ($i\in\mathbb Z$,
any real values), a clubhouse location $x$, a setup bill $F$ and natural numbers $j, d$,
the bill is
$F + d\,|p_0 - x| + \sum_{i=0}^{j-1}\bigl(|p_{-(i+1)} - x| + |p_{i+d} - x|\bigr)$.
For $d$ zero or one this is the shared setup bill plus each member's distance to $x$,
for the group of $2j+d$ members of ranks $-j$ through $j+d-1$; ranks label the chosen
members, and missing residents between them are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 12.2, p. 205, compares group outcomes
with group alternatives. Travel costs and clubhouse choice are defined here. -/
def bill (p : ℤ → ℝ) (x F : ℝ) (j d : ℕ) := F + d*|p 0 - x|+
  ∑ i ∈ range j, (|p (-((i:ℤ) + 1)) - x|+|p ((i:ℤ) + d) - x|)

/-- **Only odd-sized clubs strictly lead between consecutive square setup fees.**
Let $m\ge1$ and $m^2\le F<(m+1)^2$, and put $P=(F+m(m+1))/(2m+1)$. Call addresses
$p_i$ ($i\in\mathbb Z$) on a line admissible when $p_k-p_i\ge k-i$ for all $i\le k$, and
consider the group of $2j+d$ members of ranks $-j$ through $j+d-1$ with $d\le1$, whose
bill is $F$ plus each member's distance to the clubhouse. For admissible addresses and
every clubhouse location, the bill of such a group is at least $(2j+d)P$. For a nonempty
such group, equality holds for some admissible addresses and some clubhouse exactly when
$2j+d=2m+1$, or when $F=m^2$ and $2j+d$ is $2m-1$ or $2m$. For every premium $r$, some
nonempty such group, with some admissible addresses and some clubhouse, has bill strictly
below $(2j+d)r$ exactly when $r>P$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 12.2, p. 205, supplies the coalition
comparison. The threshold and all binding headcounts are derived here. -/
theorem critical (m : ℕ) (positive : 0 < m) (F : ℝ) (fees : (m : ℝ) ^ 2 ≤ F ∧ F < (m + 1 : ℝ) ^ 2) :
    let P := (F + m * (m + 1)) / (2 * m + 1)
    let legal := fun p : ℤ → ℝ => ∀ i k : ℤ, i≤k → (k : ℝ) - i≤p k - p i
    let possible := fun (j d : ℕ) => d≤1 ∧ 0<2 * j + d ∧
      ∃ p x, legal p ∧ bill p x F j d=(2 * j + d : ℝ) * P
    (∀ j d : ℕ, d≤1 → ∀ p, legal p → ∀ x, (2 * j + d : ℝ) * P≤bill p x F j d) ∧
      (∀ j d, possible j d ↔ (d=1 ∧ j=m) ∨ (F=(m : ℝ) ^ 2 ∧
          ((d=1 ∧ j + 1=m) ∨ (d=0 ∧ j=m)))) ∧
      ∀ r : ℝ, (∃ j d : ℕ, d≤1 ∧ 0<2 * j + d ∧
        ∃ p x, legal p ∧ bill p x F j d<(2 * j + d : ℝ) * r) ↔ P<r := by
  intro P legal possible
  have mp : 0<(m : ℝ) := by exact_mod_cast positive
  have den : 0<2 * (m : ℝ) + 1 := by linarith
  have id : P * (2 * m + 1)=F + m * (m + 1) := div_mul_cancel₀ _ den.ne'
  have lo : (m : ℝ)≤P := (le_div_iff₀ den).2 (by nlinarith only [fees.1])
  have hi : P<m + 1 := (div_lt_iff₀ den).2 (by nlinarith only [fees.2])
  have edge : P=m ↔ F=(m : ℝ) ^ 2 := by
    constructor
    · intro e; rw [e] at id; nlinarith only [id]
    · intro e; apply mul_right_cancel₀ den.ne'; nlinarith only [e, id]
  have travel (j d : ℕ) p (law : legal p) x : F + (j : ℝ) * (j + d)≤bill p x F j d := by
    induction j with
    | zero => dsimp [bill]; simpa using mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    | succ j ih =>
      have step := law (-((j:ℤ) + 1)) ((j:ℤ) + d) (by omega)
      push_cast at step; have l := neg_abs_le (p (-((j:ℤ) + 1)) - x)
      have u := le_abs_self (p ((j:ℤ) + d) - x)
      dsimp [bill] at ih ⊢; rw [sum_range_succ]; push_cast
      nlinarith only [ih, step, l, u]
  let unit := fun i : ℤ => (i : ℝ)
  have valid : legal unit := fun _ _ _ => le_rfl
  have actual (j d : ℕ) : bill unit 0 F j d=F + (j : ℝ) * (j + d) := by
    induction j with
    | zero => simp [bill, unit]
    | succ j ih =>
      dsimp only [bill] at ih ⊢; rw [sum_range_succ]; dsimp only [unit] at *
      push_cast at ih ⊢; simp only [sub_zero] at ih ⊢
      have left : -((j : ℝ) + 1)≤0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      rw [abs_of_nonpos left,
        abs_of_nonneg (by positivity : 0≤(j : ℝ) + d)]; nlinarith only [ih]
  have odd (j : ℕ) : (2 * (j : ℝ) + 1) * P≤F + j * (j + 1) ∧
      ((2 * (j : ℝ) + 1) * P=F + j * (j + 1) ↔ j=m ∨ (F=(m : ℝ) ^ 2 ∧ j + 1=m)) := by
    have diff : F + (j : ℝ) * (j + 1) - (2 * j + 1) * P=(j - m) * (j + m + 1 - 2 * P) := by
      nlinarith only [id]
    rcases lt_trichotomy j m with l|e|g
    · have jm : (j : ℝ) + 1≤m := by exact_mod_cast (Nat.succ_le_of_lt l)
      have l' : (j : ℝ)<m := by linarith
      have z : (j : ℝ) + m + 1≤2 * P := by linarith
      have non := mul_nonneg (sub_nonneg.mpr l'.le) (sub_nonneg.mpr z)
      refine ⟨by nlinarith only [diff, non], ?_⟩; constructor
      · intro eq; have z0 : (j : ℝ) + m + 1=2 * P := by
          by_contra ne
          nlinarith only [eq, diff, mul_pos (sub_pos.mpr l') (sub_pos.mpr (lt_of_le_of_ne z ne))]
        right; refine ⟨edge.mp (by linarith), ?_⟩; exact_mod_cast (show (j : ℝ) + 1=m by linarith)
      · rintro (e|⟨f, e⟩); · omega
        have v : (j : ℝ) + 1=m := by exact_mod_cast e
        rw [edge.mpr f] at diff ⊢; nlinarith only [diff, congrArg (fun x : ℝ => (j - m) * x) v, v]
    · subst j; simp; constructor <;> nlinarith only [id]
    · have jm : (m : ℝ) + 1≤j := by exact_mod_cast (Nat.succ_le_of_lt g)
      have non := mul_pos (show 0<(j : ℝ) - m by linarith)
        (show 0<(j : ℝ) + m + 1 - 2 * P by linarith)
      refine ⟨by nlinarith only [diff, non], ?_⟩; constructor
      · intro e; nlinarith only [e, diff, non]
      · rintro (e|⟨_, e⟩) <;> omega
  have even (j : ℕ) (jp : 0<j) : (2 * (j : ℝ)) * P≤F + j * j ∧
      ((2 * (j : ℝ)) * P=F + j * j ↔ j=m ∧ F=(m : ℝ) ^ 2) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
    obtain ⟨l, e⟩ := odd k; obtain ⟨u, f⟩ := odd (k + 1); push_cast at u f ⊢
    refine ⟨by nlinarith only [l, u], ?_⟩; constructor
    · intro g; have a := e.mp (by nlinarith only [g, u, l])
      have b := f.mp (by nlinarith only [g, u, l]); grind
    · rintro ⟨eq, fe⟩; have a : (k : ℝ) + 1=m := by exact_mod_cast eq
      rw [a, edge.mpr fe, fe]; ring
  have base (j d : ℕ) (bit : d≤1) : (2 * (j : ℝ) + d) * P≤F + j * (j + d) := by
    interval_cases d <;> norm_num
    · by_cases e : j=0; · subst j; simpa using (sq_nonneg (m : ℝ)).trans fees.1
      exact (even j (by omega)).1
    · exact (odd j).1
  refine ⟨fun j d hd p hp x => (base j d hd).trans (travel _ _ _ hp x), ?_, ?_⟩
  · intro j d; constructor
    · rintro ⟨hd, nz, p, x, hp, e⟩; have t := travel j d p hp x; have b := base j d hd
      interval_cases d <;> norm_num at b t e ⊢
      · obtain ⟨a, f⟩ := (even j (by omega)).2.mp (by linarith only [b, t, e]); exact ⟨f, a⟩
      · exact (odd j).2.mp (by linarith only [b, t, e])
    · rintro (⟨rfl, rfl⟩|⟨f, (⟨rfl, e⟩|⟨rfl, rfl⟩)⟩)
      · refine ⟨by decide, by omega, unit, 0, valid, ?_⟩; rw [actual]; norm_num; linarith only [id]
      · refine ⟨by decide, by omega, unit, 0, valid, ?_⟩; rw [actual]; norm_num
        exact ((odd j).2.mpr (Or.inr ⟨f, e⟩)).symm
      · refine ⟨by decide, by omega, unit, 0, valid, ?_⟩; rw [actual]; norm_num
        exact ((even _ positive).2.mpr ⟨rfl, f⟩).symm
  · intro r; constructor
    · rintro ⟨j, d, hd, nz, p, x, hp, cheap⟩
      have v := (base j d hd).trans (travel _ _ _ hp x)
      have z : 0<2 * (j : ℝ) + d := by exact_mod_cast nz
      exact lt_of_mul_lt_mul_left (v.trans_lt cheap) z.le
    · intro pr; refine ⟨m, 1, by decide, by omega, unit, 0, valid, ?_⟩; rw [actual]; norm_num
      nlinarith only [id, mul_lt_mul_of_pos_left pr den]

end MathlibExt.GameTheory.SpatialBreakawayClub
