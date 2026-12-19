/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic

/-! # Cost to attain a minimax threshold by raising terminal rewards -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TreeThresholdSubsidy

open scoped NNReal

/-- **Binary zero-sum payoff tree.** A terminal node specifies the maximizer's integral
payoff and a nonnegative real unit price for increasing it. At an upper branch the maximizer
chooses a child; at a lower branch the minimizer chooses. Subsidies apply to terminal nodes
separately even if two of them start with identical payoffs. Either player may move on two
successive levels.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 6.1.7, p. 118, concerns backward induction
in finite games of perfect information. This terminal-subsidy model is defined here. -/
inductive Tree where
  | leaf (z : ℤ) (price : ℝ≥0)
  | upper (left right : Tree)
  | lower (left right : Tree)

/-- **Attainable payoff and total bill.** Each terminal payoff may be raised by a nonnegative
real amount at its stated unit price. The resulting minimax payoff is the branchwise maximum
or minimum; the bill sums expenditure on both subtrees, including the one not played. With
the integral flag set, every terminal raise must additionally be a natural number.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 6.1.7, p. 118, gives a finite game
backward-induction result. This feasible-set convention is defined here. -/
inductive Attains (integral : Bool) : Tree → ℝ → ℝ → Prop where
  | leaf {z : ℤ} {p : ℝ≥0} {r : ℝ} (nz : 0 ≤ r) (grid : integral=true → ∃ n : ℕ, r=n) :
      Attains integral (.leaf z p) (z + r) (p * r)
  | upper {l r x y c d} : Attains integral l x c → Attains integral r y d →
      Attains integral (.upper l r) (max x y) (c + d)
  | lower {l r x y c d} : Attains integral l x c → Attains integral r y d →
      Attains integral (.lower l r) (min x y) (c + d)

/-- **Threshold price.** For a target $h$, a leaf of value $z$ and unit price $p$ has price
$p\max(0,h-z)$. A maximizer node takes the lower price of its two children; a minimizer node
adds their prices. Thus the displayed price depends on the entire order of moves, not just
the list of unmodified terminal rewards.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 6.1.7, p. 118, concerns finite game trees.
This threshold price is defined here. -/
def bill (h : ℤ) : Tree → ℝ
  | .leaf z p => p * (Int.toNat (h - z) : ℝ)
  | .upper l r => min (bill h l) (bill h r)
  | .lower l r => bill h l + bill h r

private theorem nonnegative {b t x c} (w : Attains b t x c) : 0 ≤ c := by
  induction w with
  | leaf h _ => exact mul_nonneg (by positivity) h
  | upper _ _ ih₁ ih₂ => exact add_nonneg ih₁ ih₂
  | lower _ _ ih₁ ih₂ => exact add_nonneg ih₁ ih₂

private theorem noChange (b : Bool) (t : Tree) : ∃ x, Attains b t x 0 := by
  induction t with
  | leaf z p =>
    refine ⟨(z : ℝ), ?_⟩
    simpa using (Attains.leaf (z := z) (p := p) (r := 0) (integral := b) le_rfl
      (fun _ => ⟨0, by simp⟩))
  | upper l r il ir =>
    obtain ⟨x, ax⟩ := il; obtain ⟨y, ay⟩ := ir; exact ⟨_, by simpa using ax.upper ay⟩
  | lower l r il ir =>
    obtain ⟨x, ax⟩ := il; obtain ⟨y, ay⟩ := ir; exact ⟨_, by simpa using ax.lower ay⟩

/-- **Minimum investment to reach an integer target.** For any finite binary tree of the
specified kind and any integral target, its threshold price is the least total expenditure
among terminal raises achieving at least that minimax payoff. The same least price applies
to real and integral raises, and is attained under either convention. This includes negative
initial values, zero unit prices, and trees that meet the threshold with no investment.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 6.1.7, p. 118, gives a pure equilibrium
from backward induction. The least terminal investment result is proved here. -/
theorem least_bill (h : ℤ) (b : Bool) (t : Tree) :
    IsLeast {c : ℝ | ∃ x, Attains b t x c ∧ (h : ℝ) ≤ x} (bill h t) := by
  have construct (v : Tree) : ∃ x, Attains b v x (bill h v) ∧ (h : ℝ) ≤ x := by
    induction v with
    | leaf z p =>
      let n := (h - z).toNat
      refine ⟨_, Attains.leaf (r := (n : ℝ)) (by positivity) (fun _ => ⟨n, rfl⟩), ?_⟩
      have ge : h ≤ z + (n:ℤ) := by dsimp [n]; omega
      exact_mod_cast ge
    | upper l r il ir =>
      rcases le_total (bill h l) (bill h r) with le|le
      · obtain ⟨x, w, ok⟩ := il; obtain ⟨y, n⟩ := noChange b r; rw [bill, min_eq_left le]
        exact ⟨_, by simpa using w.upper n, ok.trans (le_max_left ..)⟩
      · obtain ⟨x, n⟩ := noChange b l; obtain ⟨y, w, ok⟩ := ir; rw [bill, min_eq_right le]
        exact ⟨_, by simpa using n.upper w, ok.trans (le_max_right ..)⟩
    | lower l r il ir =>
      obtain ⟨x, w, ok⟩ := il; obtain ⟨y, v, yes⟩ := ir; exact ⟨_, w.lower v, le_min ok yes⟩
  refine ⟨construct t, ?_⟩; rintro c ⟨x, w, ok⟩
  induction w with
  | @leaf z p r nz _ =>
    dsimp [bill]; apply mul_le_mul_of_nonneg_left _ p.property
    by_cases pos : z ≤ h
    · have cast : (((h - z).toNat : ℕ) : ℝ) = (h : ℝ) - z := by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr pos)
      rw [cast]; linarith
    · have eq : (h - z).toNat=0 := by omega
      rw [eq, Nat.cast_zero]; exact nz
  | upper w₁ w₂ ih₁ ih₂ =>
    rcases le_max_iff.mp ok with L|R
    · exact (min_le_left ..).trans (le_trans (ih₁ L) (le_add_of_nonneg_right (nonnegative w₂)))
    · exact (min_le_right ..).trans (le_trans (ih₂ R) (le_add_of_nonneg_left (nonnegative w₁)))
  | lower w₁ w₂ ih₁ ih₂ => exact add_le_add (ih₁ (le_min_iff.mp ok).1) (ih₂ (le_min_iff.mp ok).2)

end MathlibExt.GameTheory.TreeThresholdSubsidy
