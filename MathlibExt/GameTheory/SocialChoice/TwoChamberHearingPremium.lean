/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Paying for two independent chamber certificates -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoChamberHearingPremium

/-- **Least expected cost of certifying a vote requiring both chambers.** Each
unheard ballot is independently affirmative with probability one half. Each
chamber needs one affirmative. There are $a,b$ unheard ballots and neither chamber
has yet approved. A question costs $c$ on the left or $d$ on the right. A rejection
permits another adaptive choice; an approval leaves just the other chamber to
check until its first approval or exhaustion. The empty chamber decides rejection.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 9.3, p. 174, relates random-turn play
to a decision procedure. The chambers and their monetary costs are specified here. -/
def audit (c d : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | a + 1, b + 1 => min (c + d * (1 - (1 / 2 : ℝ) ^ (b + 1)) + audit c d a (b + 1) / 2)
      (d + c * (1 - (1 / 2 : ℝ) ^ (a + 1)) + audit c d (a + 1) b / 2)
termination_by a b => a + b

/-- **The pivotal hearing order costs at most four thirds of the cheapest adaptive order.**
With nonnegative per-ballot costs, an optimal certificate can finish one chamber
before starting the other. If the nonempty chambers have unequal sizes, a ballot
in the smaller chamber is strictly more likely to be pivotal. Thus pivotal play
continues there until that chamber is resolved; its bill may exceed the optimum
when that chamber is costly. The factor four thirds is sharp already with one
ballot against two. At left cost six and right cost one, pivotal play also loses
strictly when both costs are positive. Costs price the resulting play; they do not
enter the two strategic players' win-or-lose objectives.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 9.3.1, p. 174, supplies the pivotal-move
criterion. The scheduling and cost premium are derived here. -/
theorem chamber : let S := fun n : ℕ => 1 - (1 / 2 : ℝ) ^ n
    let L := fun c d : ℝ => fun a b : ℕ => 2 * S a * (c + d * S b)
    (∀ c d : ℝ, 0≤c → 0≤d → ∀ a b, audit c d a b=min (L c d a b) (L d c b a)) ∧
      (∀ a b : ℕ, ((1 / 2 : ℝ) ^ a * S (b + 1)>(1 / 2 : ℝ) ^ b * S (a + 1) ↔ a<b)) ∧
      (∀ c d : ℝ, 0≤c → 0≤d → ∀ a b : ℕ, 0<a → a<b →
        L c d a b≤(4 / 3) * audit c d a b) ∧
      L 1 0 1 2=1 ∧ audit 1 0 1 2=3 / 4 ∧ L 6 1 1 2=27 / 4 ∧ audit 6 1 1 2=6 := by
  intro S L
  have recS n : S (n + 1)=(1 + S n) / 2 := by dsimp [S]; rw [pow_succ]; ring
  have sn n : 0≤S n := by dsimp [S]; exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have su n : S n≤1 := by dsimp [S]; linarith only [show 0≤(1 / 2 : ℝ) ^ n by positivity]
  have cost (c d : ℝ) (cn : 0≤c) (dn : 0≤d) (a b : ℕ) :
      audit c d a b=min (L c d a b) (L d c b a) := by
    induction a generalizing b with
    | zero =>
      simp [audit, L, S]
      simpa [S] using mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ)≤2) (sn b)) dn
    | succ a ih =>
      induction b with
      | zero =>
        simp [audit, L, S]
        simpa [S] using mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ)≤2) (sn (a + 1))) cn
      | succ b ib =>
        rw [audit, ih, ib]; change min (c + d * S (b + 1) + _ / 2) (d + c * S (a + 1) + _ / 2)=_
        let X := L c d (a + 1) (b + 1); let Y := L d c (b + 1) (a + 1)
        have ea : c + d * S (b + 1) + L c d a (b + 1) / 2=X := by dsimp [X, L]; rw [recS a]; ring
        have eb : d + c * S (a + 1) + L d c b (a + 1) / 2=Y := by dsimp [Y, L]; rw [recS b]; ring
        have la : Y≤c + d * S (b + 1) + L d c (b + 1) a / 2 := by
          dsimp [Y, L]; rw [recS a]; nlinarith only [mul_nonneg cn (sub_nonneg.mpr (su (b + 1)))]
        have lb : X≤d + c * S (a + 1) + L c d (a + 1) b / 2 := by
          dsimp [X, L]; rw [recS b]; nlinarith only [mul_nonneg dn (sub_nonneg.mpr (su (a + 1)))]
        change _=min X Y
        simp only [min_def] at *; split_ifs <;> linarith
  have anti : StrictAnti (fun n : ℕ => (1 / 2 : ℝ) ^ n) := by
    apply strictAnti_nat_of_succ_lt; intro n; rw [pow_succ]
    linarith only [show 0<(1 / 2 : ℝ) ^ n by positivity]
  refine ⟨cost, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b; dsimp [S]; rw [pow_succ, pow_succ]; constructor
    · intro h; by_contra! rev; nlinarith only [h, anti.antitone rev]
    · intro h; nlinarith only [anti h]
  · intro c d cn dn a b pos ab; rw [cost _ _ cn dn]; have two : 2≤b := by omega
    have qb := anti.antitone two; norm_num at qb
    have bound : 3 / 4≤S b := by dsimp [S]; linarith only [qb]
    have nn : 0≤L c d a b := mul_nonneg (by linarith [sn a]) (add_nonneg cn (mul_nonneg dn (sn b)))
    rcases le_total (L c d a b) (L d c b a) with x|y
    · rw [min_eq_left x]; linarith only [nn]
    · rw [min_eq_right y]; dsimp [L]; nlinarith only [mul_nonneg (mul_nonneg cn (sn a))
        (show 0≤4 * S b - 3 by linarith),
        mul_nonneg (mul_nonneg dn (sn b)) (show 0≤4 - 3 * S a by linarith [su a])]
  all_goals norm_num [audit, L, S]

end MathlibExt.GameTheory.TwoChamberHearingPremium
