/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Competing sales incentives and the value of a common cap -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SalesDelegationDilemma

/-- **Owner's operating profit under delegated quantity competition.** Demand net of
marginal cost is $A-Q$ at industry output $Q$. Give one manager a nonnegative sales
weight $x$ and the other weight $y$. Take the linear Cournot continuation quantities
$(A+2x-y)/3$ and $(A+2y-x)/3$ as given, corresponding to effective marginal costs
reduced by the managers' weights. The owners earn operating profit, not the managers'
weighted objectives. The sales weight is an objective parameter rather than a cash fee.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.1.2, p. 115, describes staged
choices. The owners' contract game at the given quantity continuation is defined here. -/
def profit (A x y : ℝ) :=
  let q := (A + 2 * x - y) / 3; let r := (A + 2 * y - x) / 3
  q * (A - q - r)

/-- **A binding common cap restrains profitable but collectively harmful sales incentives.**
Assume $A>0$. Each owner chooses any weight in $[0,T]$, with $0≤T≤A$. The unique mutual
best response is the symmetric weight $m=\min(T,A/5)$: no owner can improve by any
legal contract, not just by copying the other. At an uncapped interior solution each
owner earns $2A^2/25$, below its neutral-contract profit $A^2/9$, even though unilateral
delegation at the neutral pair is profitable. For every positive binding cap $T<A/5$,
equilibrium owner profit strictly exceeds the unconstrained equilibrium profit but stays
strictly below the profit when both weights are zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.1.2, p. 115, describes extensive
form. The owner's equilibrium, cap comparison and unilateral temptation are proved here. -/
theorem caps (A T : ℝ) (demand : 0 < A) (cap : T ∈ Set.Icc 0 A) :
    let I := Set.Icc 0 T; let m := min T (A / 5)
    let best := fun x y => x ∈ I ∧ ∀ z ∈ I, profit A z y ≤ profit A x y
    (∀ x y, best x y ∧ best y x ↔ x=m ∧ y=m) ∧
      profit A (A / 5) (A / 5)=2 * A ^ 2 / 25 ∧ profit A 0 0=A ^ 2 / 9 ∧
      profit A (A / 5) (A / 5) < profit A 0 0 ∧ profit A 0 0 < profit A (A / 4) 0 ∧
      (0<T → T<A / 5 → profit A (A / 5) (A / 5) < profit A m m ∧ profit A m m < profit A 0 0) := by
  intro I m best
  let b := fun y : ℝ => (A - y) / 4
  let R := fun y => min T (b y)
  have feasible y (hy : y ∈ I) : R y ∈ I :=
    ⟨le_min cap.1 (by dsimp [b]; linarith only [hy.2, cap.2]), min_le_left ..⟩
  have gap y x z : profit A z y - profit A x y=(2 / 9 : ℝ) * (z - x) * (2 * b y - z - x) := by
    dsimp [profit, b]; ring
  have sharp y (hy : y ∈ I) z (hz : z ∈ I) (ne : z≠R y) : profit A z y < profit A (R y) y := by
    have g := gap y (R y) z; rcases le_total T (b y) with l|l
    · have eq : R y=T := min_eq_left l; rw [eq] at g ne ⊢
      have small := lt_of_le_of_ne hz.2 ne
      nlinarith only [g, mul_pos (sub_pos.mpr small) (show 0<2 * b y - z - T by linarith)]
    · have eq : R y=b y := min_eq_right l; rw [eq] at g ne ⊢
      nlinarith only [g, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  have rule x y (hy : y ∈ I) : best x y ↔ x=R y := by
    constructor
    · intro h; by_contra ne; exact (sharp y hy x h.1 ne).not_ge (h.2 _ (feasible y hy))
    · rintro rfl; refine ⟨feasible _ hy, ?_⟩; intro z hz
      rcases eq_or_ne z (R y) with e|e
      · rw [e]
      · exact (sharp y hy z hz e).le
  have im : m ∈ I := ⟨le_min cap.1 (by positivity), min_le_left ..⟩
  have eqm : m=R m := by
    rcases le_total T (A / 5) with l|l
    · dsimp [R, b, m]; rw [min_eq_left l, min_eq_left (by linarith only [l])]
    · dsimp [R, b, m]; rw [min_eq_right l, show (A - A / 5) / 4=A / 5 by ring, min_eq_right l]
  have lips y z : |R y - R z| ≤ |y - z|/4 := by
    have h := abs_min_sub_min_le_max T (b y) T (b z)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h
    change |R y - R z| ≤ |b y - b z| at h
    rwa [show b y - b z= -(y - z) / 4 by dsimp [b]; ring, abs_div, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ)<4)] at h
  refine ⟨?_, by dsimp [profit]; ring, by dsimp [profit]; ring, ?_, ?_, ?_⟩
  · intro x y; constructor
    · rintro ⟨bx, by'⟩; have e := (rule _ _ by'.1).1 bx; have f := (rule _ _ bx.1).1 by'
      have l := lips y m; have r := lips x m; rw [← e,← eqm] at l; rw [← f,← eqm] at r
      exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [l, r])),
        sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [l, r]))⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨(rule _ _ im).2 eqm, (rule _ _ im).2 eqm⟩
  · dsimp [profit]; nlinarith only [sq_pos_of_pos demand]
  · dsimp [profit]; nlinarith only [sq_pos_of_pos demand]
  · intro t small; rw [show m=T from min_eq_left small.le]; dsimp [profit]; constructor
    · nlinarith only [mul_pos (sub_pos.mpr small) (show 0<A + 2 * (A / 5 + T) by linarith)]
    · nlinarith only [mul_pos t (show 0<A + 2 * T by linarith)]

end MathlibExt.GameTheory.SalesDelegationDilemma
