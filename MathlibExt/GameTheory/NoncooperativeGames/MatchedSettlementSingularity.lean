/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Balanced settlements on matching outcomes in a binary game -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MatchedSettlementSingularity

/-- **Expected utilities when money moves only on agreement.** Row and column each
choose zero or one. Choosing one earns its chooser a unit of private benefit whatever
the other does. On a joint zero column pays row $u$, on a joint one it pays $v$, and
there is no transfer upon disagreement. Either transfer can be signed. The players
randomize independently, choosing one with respective probabilities $x,y$ in $[0,1]$.
The ordered payoffs add private benefits and subtract the same payment from its payer.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, concerns mixed choices.
The payoff bias and restricted settlement events are specified here. -/
def utilities (u v x y : ℝ) : ℝ × ℝ :=
  let T := u * (1 - x) * (1 - y) + v * x * y
  (x + T, y - T)

/-- **For distinct interior targets only one matched-outcome settlement works.**
Choose row's and column's target probabilities $p,q$ strictly between zero and one.
For every real pair of settlements, equilibrium at the target is possible precisely
when $p≠q$ and the two amounts are $1+2q/(p-q)$ and $2(1-q)/(p-q)-1$. Under those
amounts no other pair of independent strategies, including pure strategies, is an
equilibrium. In particular equal interior targets cannot be sustained, and the sum
of the two transfers at distinct targets has magnitude $2/|p-q|$, with no uniform
bound as the target frequencies approach one another.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, compares randomized
strategies. The singularity and unique implemented profile are derived here. -/
theorem settlement (p q u v : ℝ) (row : p ∈ Set.Ioo 0 1) (col : q ∈ Set.Ioo 0 1) :
    let eq := fun x y : ℝ => x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1 ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1, (utilities u v z y).1≤(utilities u v x y).1) ∧
      ∀ z ∈ Set.Icc (0 : ℝ) 1, (utilities u v x z).2≤(utilities u v x y).2
    (eq p q ↔ p≠q ∧ u=1 + 2 * q / (p - q) ∧ v=2 * (1 - q) / (p - q) - 1) ∧
      (eq p q → |u + v|=2/|p - q| ∧ ∀ x y, eq x y ↔ x=p ∧ y=q) := by
  intro eq; let K := u + v
  let A := fun y => 1 - u + K * y; let B := fun x => 1 + u - K * x
  have first x y z : (utilities u v z y).1 - (utilities u v x y).1=(z - x) * A y := by
    dsimp [utilities, A, K]; ring
  have second x y z : (utilities u v x z).2 - (utilities u v x y).2=(z - y) * B x := by
    dsimp [utilities, B, K]; ring
  have slopes x y (h : eq x y) : (∀ z ∈ Set.Icc (0 : ℝ) 1, (z - x) * A y≤0) ∧
      ∀ z ∈ Set.Icc (0 : ℝ) 1, (z - y) * B x≤0 := by
    constructor <;> intro z hz
    · rw [← first]; exact sub_nonpos.mpr (h.2.2.1 z hz)
    · rw [← second]; exact sub_nonpos.mpr (h.2.2.2 z hz)
  have pin t a (ht : t ∈ Set.Ioo (0 : ℝ) 1) (best : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      (z - t) * a≤0) : a=0 := by
    rcases lt_trichotomy a 0 with l|e|g
    · exact False.elim ((mul_pos_of_neg_of_neg (sub_neg.mpr ht.1) l).not_ge
        (best 0 ⟨le_rfl, zero_le_one⟩))
    · exact e
    · exfalso; exact (mul_pos (sub_pos.mpr ht.2) g).not_ge (best 1 ⟨zero_le_one, le_rfl⟩)
  have facts (h : eq p q) : A q=0 ∧ B p=0 ∧ K * (p - q)=2 := by
    have z := slopes p q h; have a := pin p _ row z.1; have b := pin q _ col z.2
    exact ⟨a, b, by dsimp [A, B] at a b; linarith only [a, b]⟩
  constructor
  · constructor
    · intro h; obtain ⟨a, b, k⟩ := facts h; have ne : p≠q := by rintro rfl; linarith only [k]
      have z := (eq_div_iff (sub_ne_zero.mpr ne)).2 k
      refine ⟨ne, ?_, ?_⟩
      · rw [mul_comm (2 : ℝ) q, mul_div_assoc,← z]; dsimp [A] at a; linarith only [a]
      · rw [mul_comm (2 : ℝ) (1 - q), mul_div_assoc,← z]; dsimp [A, K] at *; linarith only [a]
    · rintro ⟨ne, uu, vv⟩; have den := sub_ne_zero.mpr ne
      have a : A q=0 := by dsimp [A, K]; rw [uu, vv]; field_simp; ring
      have b : B p=0 := by dsimp [B, K]; rw [uu, vv]; field_simp; ring
      refine ⟨⟨row.1.le, row.2.le⟩,⟨col.1.le, col.2.le⟩, ?_, ?_⟩ <;> intro z _
      · have d := first p q z; rw [a, mul_zero] at d; linarith only [d]
      · have d := second p q z; rw [b, mul_zero] at d; linarith only [d]
  · intro target; obtain ⟨a, b, k⟩ := facts target
    have kn : K≠0 := by intro z; rw [z, zero_mul] at k; norm_num at k
    have ne : p - q≠0 := by intro z; rw [z, mul_zero] at k; norm_num at k
    have z := (eq_div_iff ne).2 k
    refine ⟨by change |K|=_; rw [z, abs_div]; norm_num, ?_⟩
    intro x y; constructor
    · intro h; have tests := slopes x y h
      have g1 := tests.1 p ⟨row.1.le, row.2.le⟩; have g2 := tests.2 q ⟨col.1.le, col.2.le⟩
      have a' : A y=K * (y - q) := by dsimp [A] at *; linarith only [a]
      have b' : B x= -K * (x - p) := by dsimp [B] at *; linarith only [b]
      rw [a'] at g1; rw [b'] at g2
      have zero : K * (x - p) * (y - q)=0 := by nlinarith only [g1, g2]
      rcases mul_eq_zero.mp zero with t|t
      · have xp := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left kn); subst x
        have a0 := pin p _ row tests.1; rw [a'] at a0
        exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp a0).resolve_left kn)⟩
      · have yq := sub_eq_zero.mp t; subst y
        have b0 := pin q _ col tests.2; rw [b'] at b0
        exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp b0).resolve_left (neg_ne_zero.mpr kn)), rfl⟩
    · rintro ⟨rfl, rfl⟩; exact target

end MathlibExt.GameTheory.MatchedSettlementSingularity
