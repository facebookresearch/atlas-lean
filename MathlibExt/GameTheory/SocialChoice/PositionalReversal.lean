/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reversal symmetry for complete positional score rankings

Reversing a ballot means reversing its positions, not renaming the candidates. Numerical ties
in the social ranking are retained. A separate result explains why a fixed candidate priority
for score ties gives a different property.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes on p. 229 and Exercise 13.9 on p. 231. The exercise
asks which methods satisfy reversal symmetry. The weight classification and tie analysis here
are proved for positional scoring, not for every voting method discussed in the book.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.SocialChoice.PositionalReversal

/-- **Reversing every ballot of a finite profile.**
For a natural $n$, each strict ballot on $n$ labeled candidates assigns each candidate a
distinct position from zero (best) through the last position. Reverse each ballot in a finite
multiset by reflecting every position; multiplicities and candidate names stay unchanged.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes on p. 229, describes reversing the rankings.
Exercise 13.9, p. 231, asks about its effect; the multiset operation is defined here. -/
def reverseProfile {n : ℕ} (P : Multiset (Equiv.Perm (Fin n))) : Multiset (Equiv.Perm (Fin n)) :=
  P.map fun r => r.trans Fin.revPerm

/-- **Positional total before resolving any social ties.**
For a finite multiset of strict rankings on $n$ labeled candidates and a fixed real weight
for each position, a candidate receives the sum of the weights at its positions across the
ballots. Larger totals rank higher; equal totals give a social tie. The total is defined for
arbitrary real weights, including a constant vector and weights of either sign.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.6, p. 222, describes positional scores using
nonincreasing weights. Exercise 13.9, p. 231, asks about reversal; the unrestricted real-weight
and raw-score conventions used here are ours. -/
def total {n : ℕ} (w : Fin n → ℝ) (P : Multiset (Equiv.Perm (Fin n))) (a : Fin n) : ℝ :=
  (P.map (fun r => w (r a))).sum

/-- **Reversal of the entire weak score ranking.**
For a real positional weight vector on $n$ labeled candidates, require that on every finite
profile and every ordered pair $a,b$, the reversed total of $a$ is at most that of $b$
exactly when the original total of $b$ is at most that of $a$. Thus strict comparisons flip
and ties remain ties, even when there is no unique winner. No secondary priority is used.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes on p. 229 and Exercise 13.9, p. 231, give the
reversal question. This comparison-by-comparison interpretation with ties is defined here. -/
def Reverses {n : ℕ} (w : Fin n → ℝ) : Prop :=
  ∀ (P : Multiset (Equiv.Perm (Fin n))) a b,
    total w (reverseProfile P) a ≤ total w (reverseProfile P) b ↔ total w P b ≤ total w P a

/-- **Exact score reflection under complementary weights.**
For a finite slate and real position weights, suppose each weight plus its opposite-position
weight equals the same real number $K$. At every finite strict-ballot profile of size $N$,
each candidate's reversed total plus its original total equals $NK$. In particular the
reversed difference of any two candidates' totals is the negative of their original difference.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.9, p. 231, asks about reversal symmetry;
this complementary-weight identity and its numerical constant are derived here. -/
theorem score_reflection {n : ℕ} (w : Fin n → ℝ) {K : ℝ} (h : ∀ i, w i + w i.rev = K)
    (P : Multiset (Equiv.Perm (Fin n))) (a : Fin n) :
    total w (reverseProfile P) a + total w P a = P.card * K := by
  induction P using Multiset.induction_on with
  | empty => simp [total, reverseProfile]
  | cons r P ih =>
    simp only [reverseProfile, Multiset.map_cons, total, Multiset.sum_cons, Equiv.trans_apply,
      Fin.revPerm_apply, Multiset.card_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    linarith [h (r a)]

private def mirrorPair (n : ℕ) : Multiset (Equiv.Perm (Fin n)) :=
  (Equiv.refl _) ::ₘ Fin.revPerm ::ₘ 0

private lemma pair_invariant (n : ℕ) : reverseProfile (mirrorPair n) = mirrorPair n := by
  have inv : (Fin.revPerm (n := n)).trans Fin.revPerm = Equiv.refl _ := by ext i; simp
  simpa [reverseProfile, mirrorPair, inv] using
    (Multiset.cons_swap (Fin.revPerm (n := n)) (Equiv.refl _) 0)

private lemma pair_total {n : ℕ} (w : Fin n → ℝ) (a : Fin n) :
    total w (mirrorPair n) a = w a + w a.rev := by simp [total, mirrorPair]

/-- **Exact classification of positional reversal symmetry.**
On $m+1$ candidates, $m$ natural, fix arbitrary real position weights. Reversing all strict
ballots in every finite electorate reverses the full weak score order if and only if there
is a real $K$ with $w_i+w_{m-i}=K$ at each zero-based position $i$. The index $m-i$ is
nonnegative since $i\le m$. This includes constant vectors; no strict decrease or score
normalization is required, and equality of scores is preserved, not broken by priority.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.9, p. 231, asks about voting rules; it
does not state a classification of weight vectors. The equivalence and its proof are given here. -/
theorem reverses_iff {m : ℕ} (w : Fin (m + 1) → ℝ) :
    Reverses w ↔ ∃ K : ℝ, ∀ i, w i + w i.rev = K := by
  constructor
  · intro h
    refine ⟨w 0 + w (Fin.last m), fun i => ?_⟩
    have pair := h (mirrorPair _) i 0
    rw [pair_invariant, pair_total, pair_total, Fin.rev_zero] at pair
    rcases le_total (w i + w i.rev) (w 0 + w (Fin.last m)) with le | ge
    · exact le_antisymm le (pair.mp le)
    · exact le_antisymm (pair.mpr ge) ge
  · rintro ⟨K, h⟩ P a b
    have ha := score_reflection w h P a; have hb := score_reflection w h P b
    constructor <;> intro hh <;> linarith

/-- **Borda preserves reversal with social ties retained.**
On a nonempty slate of $m+1$ candidates, use Borda weights from $m+1$ for first place to one
for last. For every finite multiset of strict ballots, the full weak ranking in reverse-ballot
order is the opposite of the original weak ranking. The common sum of two opposite position
weights is $m+2$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.6, p. 222, gives the Borda scores. Exercise 13.9,
p. 231, asks about reversal; this result for Borda before any tie-break is proved here. -/
theorem borda_reverses (m : ℕ) : Reverses (fun i : Fin (m + 1) => (m : ℝ) + 1 - i.val) := by
  apply (reverses_iff _).mpr; refine ⟨(m : ℝ) + 2, fun i => ?_⟩
  have rev : i.val + i.rev.val = m := by rw [Fin.val_rev]; omega
  have eq : (i.val : ℝ) + i.rev.val = m := by exact_mod_cast rev
  linarith

/-- **Which common top-cutoff scores reverse?**
On $n=m+1$ candidates fix an integer $k$ with $0\le k\le n$. Give one point to each of the
first $k$ positions on every strict ballot and zero elsewhere. The full weak score ranking
reverses for all finite profiles exactly if $k=0$, $k=n$, or $2k=n$. In particular plurality
fails for three or more candidates. This concerns a fixed positional cutoff, not arbitrary
approval subsets with no specified operation for reversing them.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.9, p. 231, asks about reversal symmetry.
This top-cutoff classification, including its boundary cases, is proved here. -/
theorem cutoff_iff (m k : ℕ) (hk : k ≤ m + 1) :
    Reverses (fun i : Fin (m + 1) => if i.val < k then (1 : ℝ) else 0) ↔
      k = 0 ∨ k = m + 1 ∨ 2 * k = m + 1 := by
  rw [reverses_iff]
  constructor
  · rintro ⟨K, h⟩
    by_cases h₀ : k = 0
    · exact .inl h₀
    by_cases hall : k = m + 1
    · exact .inr (.inl hall)
    have hp : 0 < k := by omega
    have hle : ¬ m < k := by omega
    have hK : (1 : ℝ) = K := by simpa [Fin.rev_zero, hp, hle] using h 0
    right; right; by_contra! he
    by_cases lt : 2 * k < m + 1
    · let i : Fin (m + 1) := ⟨k, by omega⟩
      have a : ¬ i.val < k := by dsimp [i]; omega
      have b : ¬ i.rev.val < k := by rw [Fin.val_rev]; dsimp [i]; omega
      have hh := h i; rw [ite_eq_right a, ite_eq_right b] at hh; linarith
    · let i : Fin (m + 1) := ⟨k - 1, by omega⟩
      have a : i.val < k := by dsimp [i]; omega
      have b : i.rev.val < k := by rw [Fin.val_rev]; dsimp [i]; omega
      have hh := h i; rw [ite_eq_left a, ite_eq_left b] at hh; linarith
  · rintro (rfl | rfl | half)
    · exact ⟨0, by simp⟩
    · refine ⟨2, fun i => ?_⟩
      rw [ite_eq_left i.isLt, ite_eq_left i.rev.isLt]; norm_num
    · refine ⟨1, fun i => ?_⟩
      have hi := i.isLt
      have hr := Fin.val_rev i
      split_ifs <;> norm_num <;> omega

/-- **Plurality can fail reversal with no score ties in either election.**
On three candidates $A,B,C$, take two strict ballots $A>B>C$ and one $B>C>A$. Plurality
scores are $(2,1,0)$ in candidate order. Reversing each ballot gives scores $(1,0,2)$, hence
$C>A>B$ rather than the inverse $C>B>A$. In particular $A$ still strictly outscores $B$;
this failure does not depend on any handling of ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.9, p. 231, asks about reversal. The three
ballots and the two complete tally vectors are a counterexample constructed here. -/
theorem plurality_strict_failure :
    let P : Multiset (Equiv.Perm (Fin 3)) :=
      (Equiv.refl _) ::ₘ (Equiv.refl _) ::ₘ (finRotate 3).symm ::ₘ 0
    let w := fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0
    (total w P 0, total w P 1, total w P 2) = (2, 1, 0) ∧
    (total w (reverseProfile P) 0, total w (reverseProfile P) 1,
      total w (reverseProfile P) 2) = (1, 0, 2) := by
  have h₀ : (finRotate 3).symm (0 : Fin 3) = 2 := by decide
  have h₁ : (finRotate 3).symm (1 : Fin 3) = 0 := by decide
  have h₂ : (finRotate 3).symm (2 : Fin 3) = 1 := by decide
  norm_num [total, reverseProfile, h₀, h₁, h₂, Fin.rev]

/-- **A fixed candidate priority cannot reverse every resolved ranking.**
For any real position weights and any labeled slate of at least two candidates, there is a
profile of exactly two strict ballots on which reversing all ballots leaves the resolved
comparison of candidates 0 and 1 unchanged. Thus the full strict ranking cannot always
reverse when equal scores are settled by an unchanged smaller-label-first priority, even for
Borda. This is separate from reversal of the weak score ranking.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.9, p. 231, asks about reversal. This
two-ballot obstruction under a fixed tie convention is derived here. -/
theorem fixed_priority_fails {m : ℕ} (w : Fin (m + 2) → ℝ) :
    let pref := fun (P : Multiset (Equiv.Perm (Fin (m + 2)))) (a b : Fin (m + 2)) =>
      total w P b < total w P a ∨ (total w P b = total w P a ∧ a < b)
    ∃ P, P.card = 2 ∧ ¬ (pref (reverseProfile P) 0 1 ↔ pref P 1 0) := by
  intro pref; refine ⟨mirrorPair _, by simp [mirrorPair], ?_⟩
  rw [pair_invariant]; dsimp [pref]
  have h : (0 : Fin (m + 2)) < 1 := Fin.zero_lt_one
  simp only [h, and_true, h.not_gt, and_false, or_false]; intro he; rcases le_total
    (total w (mirrorPair _) 0) (total w (mirrorPair _) 1) with h₁ | h₁ <;> grind

end MathlibExt.GameTheory.SocialChoice.PositionalReversal
