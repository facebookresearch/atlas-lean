/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Two-row witnesses to strict dominance against two columns -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoColumnDominance

open Finset

/-- **Witnesses against a designated row.** For each alternative row $i$, write $x_i,y_i$
for its payoff gains over the designated row against the two possible columns. A pure
witness has both gains positive. A crossing witness consists of rows $i,j$ with
$x_i>0≥y_i$, $y_j>0≥x_j$, and $x_i y_j>y_i x_j$. The comparison is strict; ties do not
certify strict dominance. Payoffs may be any real numbers.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §2.4.3, equation (2.9), p. 41, gives weak
domination by a row mixture. The strict two-column witness is defined here. -/
def Witness {I : Type*} (x y : I → ℝ) := (∃ i, 0 < x i ∧ 0 < y i) ∨
  ∃ i j, 0 < x i ∧ y i ≤ 0 ∧ x j ≤ 0 ∧ 0 < y j ∧ y i * x j < x i * y j

/-- **Strict mixed dominance has a two-row certificate.** For any finite set of alternative
rows against two columns, a lottery improves strictly in both columns exactly when a pure
or crossing witness exists. In the crossing case two positive probabilities suffice and
can make the two gains equal. In the absence of a witness there is a lottery on the two
columns against which every alternative has nonpositive gain, certifying failure even for
unrestricted mixtures of rows. The empty set of alternative rows is allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §2.4.3, equation (2.9), p. 41, treats weak
mixed domination. The strict two-row test and separating column lottery are proved here. -/
theorem test {I : Type*} [Fintype I] (x y : I → ℝ) :
    let wins := ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i)=1 ∧
      0 < ∑ i, p i * x i ∧ 0 < ∑ i, p i * y i
    let sep := ∃ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, t * x i + (1 - t) * y i ≤ 0
    (wins ↔ Witness x y) ∧ (sep ↔ ¬wins) := by
  classical
  intro wins sep
  have clash (s : sep) : ¬wins := by
    rintro ⟨p, np, _, a, b⟩; obtain ⟨t,⟨l, u⟩, s⟩ := s
    have all := sum_nonpos (s := univ) fun i _ => mul_nonpos_of_nonneg_of_nonpos (np i) (s i)
    have row i : p i * (t * x i + (1 - t) * y i)=t * (p i * x i) + (1 - t) * (p i * y i) := by ring
    simp_rw [row, sum_add_distrib,← mul_sum] at all
    rcases lt_or_eq_of_le l with h | h
    · linarith [mul_pos h a, mul_nonneg (sub_nonneg.mpr u) b.le]
    · rw [← h] at all; linarith
  have play (w : Witness x y) : wins := by
    rcases w with ⟨i, a, b⟩|⟨i, j, xi, yi, xj, yj, det⟩
    · refine ⟨fun k => if k=i then 1 else 0, ?_, by simp, ?_, ?_⟩
      · intro k; dsimp; split_ifs <;> norm_num
      · simpa [ite_mul] using a
      · simpa [ite_mul] using b
    · let A := y j - x j; let B := x i - y i
      have ap : 0 < A := by dsimp [A]; linarith
      have bp : 0 < B := by dsimp [B]; linarith
      let p := fun k => (if k=i then A / (A + B) else 0) + (if k=j then B / (A + B) else 0)
      have mix (f : I → ℝ) : (∑ k, p k * f k) = (A * f i + B * f j) / (A + B) := by
        dsimp [p]; simp_rw [add_mul, ite_mul, zero_mul, sum_add_distrib]; simp; ring
      have gain : 0 < (x i * y j - y i * x j) / (A + B) := div_pos (sub_pos.mpr det) (add_pos ap bp)
      refine ⟨p, fun k => by dsimp [p]; split_ifs <;> positivity, ?_, ?_, ?_⟩
      · simpa [div_self (add_pos ap bp).ne'] using mix (fun _ => 1)
      · rw [mix]; convert gain using 1; dsimp [A, B]; ring
      · rw [mix]; convert gain using 1; dsimp [A, B]; ring
  have block (no : ¬Witness x y) : sep := by
    by_cases ex : ∃ i, 0 < x i
    · obtain ⟨i, xi⟩ := ex; let S := univ.filter fun j => 0 < x j
      obtain ⟨a, am, best⟩ := exists_max_image S (fun j => y j / x j) ⟨i, by simpa [S] using xi⟩
      have xa := (mem_filter.mp am).2
      have ya : y a ≤ 0 := le_of_not_gt fun p => no (Or.inl ⟨a, xa, p⟩)
      let c := -y a / x a; have nc : 0 ≤ c := div_nonneg (neg_nonneg.mpr ya) xa.le
      have support (j) : c * x j + y j ≤ 0 := by
        by_cases xj : 0 < x j
        · have h := best j (by simpa [S] using xj); have q := (div_le_div_iff₀ xj xa).1 h
          by_contra! bad; have nope := mul_pos bad xa
          dsimp [c] at nope; field_simp at nope; linarith
        · by_cases yj : 0 < y j
          · have h : x a * y j ≤ y a * x j := le_of_not_gt fun d =>
              no (Or.inr ⟨a, j, xa, ya, le_of_not_gt xj, yj, d⟩)
            by_contra! bad; have nope := mul_pos bad xa
            dsimp [c] at nope; field_simp at nope; linarith
          · linarith [mul_nonpos_of_nonneg_of_nonpos nc (le_of_not_gt xj)]
      have den : 0 < c + 1 := by linarith
      refine ⟨c / (c + 1),⟨div_nonneg nc den.le, (div_le_one den).2 (by linarith)⟩, ?_⟩
      intro j; by_contra! bad; have nope := mul_pos bad den
      field_simp at nope; linarith [support j]
    · exact ⟨1, by norm_num, fun i => by simpa using (le_of_not_gt fun h => ex ⟨i, h⟩)⟩
  exact ⟨⟨fun w => by by_contra nw; exact clash (block nw) w, play⟩,
    ⟨clash, fun nw => block (fun w => nw (play w))⟩⟩

end MathlibExt.GameTheory.TwoColumnDominance
