/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # The wholesale markup when the fixed fee is capped -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FranchiseFeeCeiling

/-- **Accepted franchise contract.** Inverse retail demand is $2-q$ and marginal production
cost is zero. The manufacturer offers a wholesale unit price $2-2t$, for $0≤t≤1$, and a
fixed fee $f$. The retailer may decline for zero, accepts when indifferent, and otherwise
chooses its order quantity. At its optimal order $q=t$, gross retail profit is $t^2$.
An accepted nonnegative fee cannot exceed that profit or the liquidity ceiling $L$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.1.2, p. 115, models a sequence of
moves. The continuous two-part price contract with a constrained fixed fee is defined here. -/
def Accepts (L t f : ℝ) := t ∈ Set.Icc 0 1 ∧ 0 ≤ f ∧ f ≤ L ∧ f ≤ t ^ 2

/-- **Unique upstream optimum in three liquidity regimes.** Fix a nonnegative fee limit.
The maximizing contract uses $t=\min(1,\max(1/2,\sqrt L))$ and charges the lesser of
$L$ and $t^2$ up front. At a limit at most $1/4$ the wholesale price remains one; between
$1/4$ and one the contract charges the entire limit and leaves zero retail rent; from one
onward the wholesale markup is zero and the fixed fee is one. The manufacturer's comparison
is over accepted contracts. The retailer's payoff reduction for ordering $q$ instead of
$t$ is exactly $(q-t)^2$, irrespective of the fee. Boundary equalities are included.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.1.2, p. 115, sets out the sequential
setting. The optimal two-part contract under a liquidity ceiling is proved here. -/
theorem optimum (L : ℝ) (cap : 0 ≤ L) :
    let T := min 1 (max (1 / 2) (Real.sqrt L)); let F := min L (T ^ 2)
    let U := fun t f : ℝ => 2 * (1 - t) * t + f
    Accepts L T F ∧ (∀ t f, Accepts L t f → U t f ≤ U T F ∧
      (U t f=U T F ↔ t=T ∧ f=F)) ∧ (T=1 / 2 ↔ L ≤ 1 / 4) ∧ (T=1 ↔ 1 ≤ L) ∧
      ∀ t f q : ℝ, (t ^ 2 - f) - (((2 - q) - (2 - 2 * t)) * q - f)=(q - t) ^ 2 := by
  intro T F U
  have root := Real.sq_sqrt cap; have rn := Real.sqrt_nonneg L
  have band : 1 / 2 ≤ T ∧ T ≤ 1 := ⟨le_min (by norm_num) (le_max_left ..), min_le_left ..⟩
  have small : T=1 / 2 ↔ L ≤ 1 / 4 := by
    dsimp [T]; constructor
    · intro eq; by_contra! more; have h : 1 / 2 < Real.sqrt L := by nlinarith
      have z : (1 / 2 : ℝ) < 1 := by norm_num
      exact (lt_min z (h.trans_le (le_max_right ..))).ne' eq
    · intro hi; have h : Real.sqrt L ≤ 1 / 2 := by nlinarith
      rw [max_eq_left h]; norm_num
  have large : T=1 ↔ 1 ≤ L := by
    dsimp [T]; constructor
    · intro eq; by_contra! less; have h : Real.sqrt L < 1 := by nlinarith
      exact (lt_of_le_of_lt (min_le_right ..) (max_lt (by norm_num) h)).ne eq
    · intro hi; have h : 1 ≤ Real.sqrt L := by nlinarith
      exact min_eq_left (h.trans (le_max_right ..))
  have interior (lo : 1 / 2 < T) (hi : T < 1) : T=Real.sqrt L := by
    dsimp [T] at lo hi ⊢; simp only [min_def, max_def] at *; split_ifs at * <;> linarith
  have lhs (lo : 1 / 2 < T) : F=T ^ 2 := by
    rcases band.2.eq_or_lt with eq|hi
    · exact min_eq_right (by rw [eq]; simpa using large.mp eq)
    · exact min_eq_right (by rw [interior lo hi, root])
  have rhs (hi : T < 1) : F=L := by
    rcases band.1.eq_or_lt with eq|lo
    · exact min_eq_left (by rw [← eq]; norm_num; linarith [small.mp eq.symm])
    · exact min_eq_left (by rw [interior lo hi, root])
  have accepted : Accepts L T F := ⟨⟨by linarith [band.1], band.2⟩,
    le_min cap (sq_nonneg _), min_le_left .., min_le_right ..⟩
  refine ⟨accepted, ?_, small, large, by intros; ring⟩
  intro t f ok; obtain ⟨⟨tn, tu⟩, _, fl, ft⟩ := ok
  rcases lt_trichotomy t T with lt|eq|gt
  · have strict : U t f < U T F := by
      rcases band.1.eq_or_lt with e|lo
      · have fe := rhs (by linarith : T < 1); dsimp [U]; rw [fe,← e]; rw [← e] at lt
        nlinarith [sq_pos_of_pos (sub_pos.mpr lt)]
      · rw [lhs lo]; dsimp [U]; nlinarith [mul_pos (sub_pos.mpr lt)
          (by linarith [band.2] : 0 < 2 - t - T)]
    exact ⟨strict.le, by grind⟩
  · subst t; have b : f ≤ F := le_min fl ft
    dsimp [U]; exact ⟨by linarith, by simp⟩
  · have hi : T < 1 := gt.trans_le tu; have eq := rhs hi
    have strict : U t f < U T F := by
      dsimp [U]; rw [eq]
      nlinarith [mul_pos (sub_pos.mpr gt) (by linarith [band.1] : 0 < t + T - 1)]
    exact ⟨strict.le, by grind⟩

end MathlibExt.GameTheory.FranchiseFeeCeiling
