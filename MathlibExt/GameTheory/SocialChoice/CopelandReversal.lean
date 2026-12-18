/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.VotingRules
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reversing Copeland rankings with tied pairwise contests

Scores here come from pairwise majority contests, not points attached to ballot positions.
We distinguish counting strict wins, subtracting losses, and awarding a specified tie credit.
The social ranking retains score ties rather than imposing a priority between equal scores.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes on p. 229, describes Copeland's selection by number
of pairwise wins. Exercise 13.9, p. 231, asks about reversal. The tie-credit parameter, its
exact classification and the separating ballot profile are developed here.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.SocialChoice.CopelandReversal

open ArrowWanted Finset

/-- **Reversal of a strict preference profile.**
For any strict-ballot profile, reverse each voter's preference relation, retaining the voter
and candidate labels. Candidate $a$ is preferred to $b$ on the reversed ballot precisely when
$b$ was preferred to $a$ on the original ballot.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes p. 229 and Exercise 13.9, p. 231, specify ballot
reversal; this operation on strict orders implements that premise. -/
def reverse {C V : Type*} (P : Profile C V) : Profile C V := fun i =>
  ⟨fun a b => (P i).lt b a, (P i).irrefl, fun h g => (P i).trans g h,
    fun h => (P i).total (Ne.symm h)⟩

variable {C V : Type*} [Fintype C] [Fintype V] [DecidableEq C]

private lemma reverse_net (P : Profile C V) (a b : C) :
    netPreference (reverse P) a b = -netPreference P a b := by
  classical
  unfold netPreference
  simp only [reverse, ArrowWanted.StrictTotalOrder.lt, neg_sub]
  congr

private def points (t : ℝ) (z : ℤ) : ℝ := if 0 < z then 1 else if z = 0 then t else 0

open Classical in
/-- **Pairwise-win score with a tie credit in any semiring.**
Fix a semiring $K$ and a credit $t\in K$. On a finite candidate set and finite electorate with
strict ballots, a candidate $a$ gets one point for each other candidate $b$ that a strict majority
prefers $a$ to, zero when a strict majority prefers $b$ to $a$, and $t$ when neither has a strict
majority. The score is the number of such wins plus $t$ times the number of such ties; $a$ is not
compared with itself.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes p. 229, describes counting pairwise wins. Exercise
13.9, p. 231, asks about reversal. The convention with a tie credit is defined here. -/
def tieCreditScore {K : Type*} [Semiring K] {C V : Type*} [Fintype C] [Fintype V] (t : K)
    (P : Profile C V) (a : C) : K :=
  ((univ.filter fun b => b ≠ a ∧ CondorcetCycle.MajorityPrefers P a b).card : K) +
    t * ((univ.filter fun b =>
      b ≠ a ∧ ¬ CondorcetCycle.MajorityPrefers P a b ∧
        ¬ CondorcetCycle.MajorityPrefers P b a).card : K)

/-- **Pairwise-win score with a real tie credit.**
On a finite candidate set and finite electorate with strict ballots, this is `tieCreditScore`
with a real credit $t$: one point for each pairwise majority win, zero for a loss and $t$ for a
contest with no strict majority either way, a candidate not being compared with itself. The
score orders candidates by larger totals; at $t=0$ it counts strict wins.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes p. 229, describes counting pairwise wins. Exercise
13.9, p. 231, asks about reversal. The convention with real tie credit is defined here. -/
def score (t : ℝ) (P : Profile C V) (a : C) : ℝ :=
  tieCreditScore t P a

/-- **The real tie-credit score as a sum over rivals.**
For a finite strict-ballot profile, a candidate $a$ and a real credit $t$, the score of $a$ is
the sum over the other candidates $b$ of $1$ if the net preference for $a$ over $b$ is positive,
$t$ if it is zero, and $0$ if it is negative.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes p. 229, describes counting pairwise wins. This
rewriting of the score through net preferences is proved here. -/
theorem score_eq_sum (t : ℝ) (P : Profile C V) (a : C) :
    score t P a = ∑ b ∈ univ.erase a, if 0 < netPreference P a b then 1
      else if netPreference P a b = 0 then t else 0 := by
  classical
  change _ = ∑ b ∈ univ.erase a, points t (netPreference P a b)
  have split (z : ℤ) : points t z = (if 0 < z then 1 else 0) + t * (if z = 0 then 1 else 0) := by
    rcases lt_trichotomy z 0 with h | rfl | h
    · simp [points, h.not_gt, h.ne]
    · simp [points]
    · simp [points, h, h.ne']
  simp only [split, sum_add_distrib, ← mul_sum, sum_boole, score, tieCreditScore]
  have tie (b : C) : (¬ CondorcetCycle.MajorityPrefers P a b ∧
      ¬ CondorcetCycle.MajorityPrefers P b a) ↔ netPreference P a b = 0 := by
    rw [majorityPrefers_iff_netPreference_pos, majorityPrefers_iff_netPreference_pos,
      netPreference_antisymm P b a]
    omega
  congr 1
  · congr 2; ext b; simp [majorityPrefers_iff_netPreference_pos, and_comm]
  · congr 3; ext b; simp only [mem_filter, mem_univ, mem_erase, true_and, ← tie]; tauto

private lemma score_eq_points (t : ℝ) (P : Profile C V) (a : C) :
    score t P a = ∑ b ∈ univ.erase a, points t (netPreference P a b) :=
  score_eq_sum t P a

/-- **The number of tied rivals.**
For one candidate in a finite strict-ballot electorate on a finite slate, count the distinct
other candidates with equal numbers of ballots on either side of their head-to-head contest.
This number can vary from candidate to candidate even though every individual ballot is strict.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.9, p. 231, asks for reversal properties.
This auxiliary tied-contest count is defined here. -/
def ties (P : Profile C V) (a : C) : ℕ :=
  ((univ.erase a).filter fun b => netPreference P a b = 0).card

private lemma pair_reflect (t : ℝ) (z : ℤ) : points t (-z) + points t z =
    1 + (2 * t - 1) * (if z = 0 then 1 else 0) := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · simp [points, h, h.not_gt, h.ne]
  · simp [points]; ring
  · simp [points, h, h.not_gt, h.ne']

/-- **Score reflection including each candidate's tied contests.**
Let $m$ be the number of candidates and $T_a$ the number of other candidates tied with $a$
in pairwise votes at a finite strict-ballot profile. With real tie credit $t$, candidate $a$'s
original and reversed scores add to $(m-1)+(2t-1)T_a$. Here $m\ge1$ since $a$ is on the slate.
At half credit the sum is constant across candidates, including for an even or empty electorate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.9, p. 231, asks about reversal; the exact
candidate-dependent correction for ties and the half-credit consequence are proved here. -/
theorem score_reflection (t : ℝ) (P : Profile C V) (a : C) :
    score t (reverse P) a + score t P a = (Fintype.card C : ℝ) - 1 + (2 * t - 1) * ties P a := by
  rw [score_eq_points, score_eq_points]
  simp only [reverse_net, ← sum_add_distrib, pair_reflect]
  rw [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul]
  simp [ties, card_erase_of_mem, Nat.cast_pred (Fintype.card_pos_iff.mpr ⟨a⟩)]

/-- **Equal tie counts suffice even when ties get no credit.**
For a finite electorate and finite slate, suppose each candidate ties exactly the same number
of other candidates head to head. Then for any real pairwise tie credit the complete weak
score ranking reverses. This covers strict wins alone when every pairwise contest is decisive;
it does not demand that the social scores themselves be distinct.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes p. 229, describes counting wins. Exercise 13.9,
p. 231, asks about reversal; this sufficient condition on a profile is proved here. -/
theorem equal_ties_reverses (t : ℝ) (P : Profile C V) (same : ∀ a b, ties P a = ties P b)
    (a b : C) : score t (reverse P) a ≤ score t (reverse P) b ↔ score t P b ≤ score t P a := by
  have ha := score_reflection t P a; have hb := score_reflection t P b
  rw [same a b] at ha; constructor <;> intro h <;> linarith

omit [DecidableEq C] in
/-- **Counting strict wins is reversal symmetric for an odd electorate.**
On any finite slate with an odd number of strict ballots, reversing all the ballots reverses
the full weak ranking by number of pairwise wins. Score ties between candidates remain ties;
there are no pairwise ties between distinct candidates in this case.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes p. 229, describes the win-count rule. Exercise
13.9, p. 231, asks about reversal. This odd-electorate qualification is proved here. -/
theorem odd_win_reversal (P : Profile C V) (odd : Odd (Fintype.card V)) (a b : C) :
    score 0 (reverse P) a ≤ score 0 (reverse P) b ↔ score 0 P b ≤ score 0 P a := by
  classical
  have zero (x : C) : ties P x = 0 := by
    unfold ties; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
    intro y hy tie
    have no : ¬ CondorcetCycle.MajorityPrefers P x y := by
      rw [majorityPrefers_iff_netPreference_pos, tie]; exact lt_irrefl _
    have yes := majorityPrefers_of_not P odd (mem_erase.mp hy).1.symm no
    rw [majorityPrefers_iff_netPreference_pos, netPreference_antisymm P y x, tie] at yes
    omega
  exact equal_ties_reverses 0 P (fun x y => (zero x).trans (zero y).symm) a b

/-- **Full weak-ranking reversal at a fixed profile.**
At any finite strict profile use real tie credit $t$. For each pair $a,b$ let $g=S_a-S_b$
be their original score gap and $h=(2t-1)(T_a-T_b)$, where $T$ counts tied rivals. The full
score ranking reverses, retaining social ties, exactly if every positive $g$ exceeds $h$,
every negative $g$ is less than $h$, and a zero $g$ has $h=0$. In particular equal tie counts
for all candidates suffice for any $t$; pairwise contests need not all be decisive.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.9, p. 231, asks about reversal symmetry;
this comparison test for the tie-credit extension of the p. 229 rule is proved here. -/
theorem profile_iff (t : ℝ) (P : Profile C V) :
    (∀ a b, score t (reverse P) a ≤ score t (reverse P) b ↔ score t P b ≤ score t P a) ↔
      ∀ a b, let g := score t P a - score t P b
             let h := (2 * t - 1) * ((ties P a : ℝ) - ties P b)
             (0 < g → h < g) ∧ (g < 0 → g < h) ∧ (g = 0 → h = 0) := by
  have gap (a b : C) : score t (reverse P) a - score t (reverse P) b =
      (2 * t - 1) * ((ties P a : ℝ) - ties P b) - (score t P a - score t P b) := by
    rw [mul_sub]; linarith [score_reflection t P a, score_reflection t P b]
  constructor
  · intro H a b; dsimp only
    have x := H a b; have y := H b a; have e := gap a b
    exact ⟨fun h => by linarith [not_le.mp (mt y.mp (by linarith))],
      fun h => by linarith [not_le.mp (mt x.mp (by linarith))],
      fun h => by linarith [x.mpr (by linarith), y.mpr (by linarith)]⟩
  · intro H a b; obtain ⟨pos, neg, eq⟩ := H a b
    rcases lt_trichotomy (score t P a - score t P b) 0 with h | h | h
    · have := neg h; constructor <;> intro h₁ <;> linarith [gap a b]
    · have := eq h; constructor <;> intro h₁ <;> linarith [gap a b]
    · have := pos h; constructor <;> intro h₁ <;> linarith [gap a b]

omit [DecidableEq C] in
/-- **Wins minus losses always negates under reversal.**
On a finite candidate set with finitely many strict ballots, reversing all ballots negates
every candidate's number of majority wins minus its number of majority losses. Tied pairwise
contests affect neither count. Hence the complete score order reverses, even with tied pairs
and tied social scores. This signed convention is not the unadjusted number of wins.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.9, p. 231, asks about reversal. The notes on
p. 229 describe wins; the reversal identity for the signed convention is proved here. -/
theorem signed_reversal (P : Profile C V) (a : C) :
    copelandScore (reverse P) a = -copelandScore P a := by
  classical
  have swap (x y : C) : CondorcetCycle.MajorityPrefers (reverse P) x y ↔
      CondorcetCycle.MajorityPrefers P y x := by
    rw [majorityPrefers_iff_netPreference_pos, majorityPrefers_iff_netPreference_pos,
      reverse_net, netPreference_antisymm P x y, neg_neg]
  simp [copelandScore, swap, neg_sub]

private lemma strict_wins (P : Profile C V) (a : C) : score 0 P a =
    ((univ.filter fun b => 0 < netPreference P a b).card : ℝ) := by
  classical
  simp only [score_eq_points, points, ite_self, sum_boole]
  congr 2; ext b
  by_cases eq : b = a <;> simp [eq, netPreference_self]

private lemma split_score (t : ℝ) (P : Profile C V) (a : C) :
    score t P a = score 0 P a + t * ties P a := by
  classical
  have split (z : ℤ) : points t z = points 0 z + t * (if z = 0 then 1 else 0) := by
    by_cases hz : z = 0 <;> simp [points, hz]
  rw [score_eq_points, score_eq_points]
  simp only [split, sum_add_distrib, ← mul_sum, sum_boole]; rfl

omit [DecidableEq C] in
/-- **Half-credit Copeland ranks by wins minus losses.**
With strict individual rankings on a finite nonempty slate, one point per win and half a point
per tied pair give the same full weak ordering as counting wins minus losses. More precisely,
twice a candidate's half-credit score equals the number of its rivals plus its signed score.
The equality includes empty electorates and candidates tied in the social order.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes p. 229, describes counting pairwise wins. Exercise
13.9, p. 231, asks about reversal. This normalization for two other conventions is proved here. -/
theorem half_eq_signed (P : Profile C V) (a : C) :
    2 * score (1 / 2) P a = (Fintype.card C : ℝ) - 1 + copelandScore P a := by
  classical
  have sc : (copelandScore P a : ℝ) = score 0 P a - score 0 (reverse P) a := by
    rw [strict_wins, strict_wins]; unfold copelandScore
    push_cast
    congr 3 <;> ext b <;> simp [majorityPrefers_iff_netPreference_pos, reverse_net,
      netPreference_antisymm P b a]
  rw [sc, split_score]; have h := score_reflection 0 P a; linarith

local notation "posTable" =>
  (![![0, 1, 2, 3], ![2, 0, 1, 3], ![1, 2, 0, 3], ![1, 2, 3, 0], ![3, 1, 2, 0], ![2, 3, 1, 0]] :
    Fin 6 → Fin 4 → Fin 4)

/-- **Six ballots separating the possible tie credits.**
On four labels $A,B,C,D$, take the three cyclic ballots $ABC,BCA,CAB$ twice each. In one copy
put $D$ last and in the other put $D$ first. The three original candidates have a majority
cycle with margins two, and $D$ ties each of them. These are six strict, complete ballots.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.9, p. 231, asks which methods reverse.
This profile distinguishing tie conventions is constructed here. -/
def sixBallots : Profile (Fin 4) (Fin 6) := fun i =>
  ⟨fun a b => posTable i a < posTable i b, fun _ => lt_irrefl _, fun h g => h.trans g,
    fun ne => lt_or_gt_of_ne (fun eq =>
      ne ((show ∀ i, Function.Injective (posTable i) by decide) i eq))⟩

private lemma witness_margin (a b : Fin 4) : netPreference sixBallots a b =
    ![![0, 2, -2, 0], ![-2, 0, 2, 0], ![2, -2, 0, 0], ![0, 0, 0, 0]] a b := by
  let n (x y : Fin 4) := (univ.filter fun i : Fin 6 => posTable i x < posTable i y).card
  have eq (x y : Fin 4) : netPreference sixBallots x y = (n x y : ℤ) - n y x := by
    unfold netPreference; dsimp only [n, sixBallots, ArrowWanted.StrictTotalOrder.lt]; congr
  rw [eq]; revert a b; decide

/-- **Reversing the six ballots preserves both score levels.**
For the profile with $D$ first on half the ballots, last on half, and cyclic preferences on
$A,B,C$ in each half, each of $A,B,C$ has score $1 + t$ and $D$ has score $3t$. After ballot
reversal every score is unchanged. Thus at zero tie credit the same three candidates beat
$D$ in both directions, without invoking any priority to resolve social ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.9, p. 231, asks about reversal; these
score vectors for an actual finite profile are calculated here. -/
theorem witness_scores (t : ℝ) (a : Fin 4) :
    score t sixBallots a = (if a = 3 then 3 * t else 1 + t) ∧
    score t (reverse sixBallots) a = (if a = 3 then 3 * t else 1 + t) := by
  fin_cases a <;>
    simp [score_eq_sum, sum_erase_eq_sub, Fin.sum_univ_succ, reverse_net,
      witness_margin] <;> ring

/-- **Universal reversal classifies the credit for a tied pair.**
Give one point for a pairwise victory, zero for a defeat and a fixed real $t$ for a tied
contest. The full weak social score ranking reverses upon reversing the ballots for every
strict-ballot profile with candidates labelled by `Fin (m + 1)` and voters by `Fin n`, for all
$m$ and $n$, if and only if $t=1 / 2$. The necessity already follows on four candidates and
six voters. This is about raw score comparisons; it is not a claim that a fixed priority order
reverses a resolved tie.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.9, p. 231, asks about the textbook rules.
The all-electorate classification of a real credit for a tied pair is proved here. -/
theorem universal_iff (t : ℝ) :
    (∀ (m n : ℕ) (P : Profile (Fin (m + 1)) (Fin n)) (a b : Fin (m + 1)),
      score t (reverse P) a ≤ score t (reverse P) b ↔ score t P b ≤ score t P a) ↔ t = 1 / 2 := by
  constructor
  · intro H; have h := H 3 6 sixBallots 0 3
    have x := witness_scores t 0; have y := witness_scores t 3
    norm_num at x y
    rw [x.2, y.2, x.1, y.1] at h
    rcases le_total (1 + t) (3 * t) with hp | hp
    · linarith [h.mp hp]
    · linarith [h.mpr hp]
  · rintro rfl m n P a b
    have x := score_reflection (1 / 2) P a; have y := score_reflection (1 / 2) P b
    norm_num at x y; constructor <;> intro h <;> linarith

end MathlibExt.GameTheory.SocialChoice.CopelandReversal
