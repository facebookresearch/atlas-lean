/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# The number picking game

**An infinite game with a unique three-point optimal law.**
Each player chooses a positive integer. At distance one the larger choice earns one; at
larger distances the smaller choice earns two; equal picks score zero. For independent,
countably additive strategies the zero-sum value is zero. Both players' unique optimal law
assigns masses $1/4,1/2,1/4$ to $1,2,3$, respectively, and no mass to the remaining integers.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 2.14, p. 52, poses the game and asks for its
value and optimal strategies. The countable-law solution and uniqueness proof are given here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.NumberPicking

/-- **Net payoff to the first picker.**
For positive integers $i,j$ chosen by the row and column player, respectively, ties pay zero.
For adjacent choices the higher picker receives one unit from the lower. At any greater
distance the lower picker receives two from the higher. The column player's payoff is the
negative of the row player's.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 2.14, p. 52, gives the rules and poses the
optimization question; this signed payoff encoding is defined here. -/
def payoff (i j : ℕ+) : ℝ :=
  if i.val = j.val then 0 else if i.val + 1 = j.val then -1 else if j.val + 1 = i.val then 1
  else if i.val < j.val then 2 else -2

/-- **Countably additive strategies on the positive integers.**
A strategy assigns a nonnegative real mass to each positive integer, with the series of all
masses summing to one. Infinite support is allowed; no choice of zero is available.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 2.14, p. 52, specifies the pure choices; this
space of countably additive mixed strategies is defined here. -/
@[ext] structure Law where
  mass : ℕ+ → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : HasSum mass 1

/-- **Expected payoff for independent number picks.**
For two probability laws $p,q$ on the positive integers with nonnegative real masses and
total mass one, sum the row payoff at $(i,j)$ weighted by $p_iq_j$ over all ordered pairs.
The series converges absolutely because the absolute payoff never exceeds two.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 2.14, p. 52, poses the number picking game.
The independent product expectation and its convergence are justified here. -/
noncomputable def expected (p q : Law) : ℝ :=
  ∑' z : ℕ+ × ℕ+, p.mass z.1 * (q.mass z.2 * payoff z.1 z.2)

private theorem bounded (i j : ℕ+) : |payoff i j| ≤ 2 := by
  unfold payoff; split_ifs <;> norm_num

private theorem skew (i j : ℕ+) : payoff i j = -payoff j i := by
  unfold payoff; split_ifs <;> norm_num <;> omega

private theorem converges (p q : Law) :
    Summable (fun z : ℕ+ × ℕ+ => p.mass z.1 * (q.mass z.2 * payoff z.1 z.2)) := by
  have joint := p.total.summable.mul_of_nonneg q.total.summable p.nonneg q.nonneg
  apply (joint.mul_right 2).of_norm_bounded
  intro z
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nonneg _), abs_of_nonneg (q.nonneg _)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (bounded ..) (mul_nonneg (p.nonneg _) (q.nonneg _))

private theorem rows (p q : Law) : expected p q =
    ∑' i, p.mass i * ∑' j, q.mass j * payoff i j := by
  rw [expected, (converges p q).tsum_prod]; apply tsum_congr; intro i
  exact tsum_mul_left (a := p.mass i) (f := fun j => q.mass j * payoff i j)

private theorem transpose (p q : Law) : expected p q = -expected q p := by
  unfold expected
  rw [← (Equiv.prodComm ℕ+ ℕ+).tsum_eq
    (fun z : ℕ+ × ℕ+ => q.mass z.1 * (p.mass z.2 * payoff z.1 z.2)),
    ← tsum_neg]
  apply tsum_congr; rintro ⟨i, j⟩; change _ = -(q.mass j * (p.mass i * payoff j i))
  rw [skew i j]; ring

private abbrev three : Finset ℕ+ := {1, 2, 3}

private theorem three_sum (f : ℕ+ → ℝ) : ∑ i ∈ three, f i = f 1 + f 2 + f 3 := by
  simp [three, Finset.sum_insert, show (1 : ℕ+) ≠ 2 by decide, show (1 : ℕ+) ≠ 3 by decide,
    show (2 : ℕ+) ≠ 3 by decide, add_assoc]

/-- **The candidate law for either player.**
The law on the positive integers assigns probability $1/4$ each to one and three and
probability $1/2$ to two. Every integer from four onward receives zero probability.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 2.14, p. 52, asks for optimal strategies; the
three actions, numerical weights and their certification are derived here. -/
noncomputable def optimal : Law :=
  let w (i : ℕ+) : ℝ :=
    if i = 1 then 1 / 4 else if i = 2 then 1 / 2 else if i = 3 then 1 / 4 else 0
  { mass := w
    nonneg i := by unfold w; split_ifs <;> norm_num
    total := by
      have e : w 1 + w 2 + w 3 = 1 := by norm_num [w]
      rw [← e, ← three_sum]
      apply hasSum_sum_of_ne_finset_zero
      intro i hi
      simp only [three, Finset.mem_insert, Finset.mem_singleton] at hi
      unfold w; split_ifs <;> tauto }

private theorem off {i : ℕ+} (h : i ∉ three) : optimal.mass i = 0 := by
  simp only [three, Finset.mem_insert, Finset.mem_singleton] at h
  simp [optimal, show i ≠ 1 by tauto, show i ≠ 2 by tauto, show i ≠ 3 by tauto]

private def atom (i : ℕ+) : Law where
  mass j := if j = i then 1 else 0
  nonneg j := by split <;> norm_num
  total := hasSum_ite_eq i 1

private theorem pure_expected (p : Law) (i : ℕ+) :
    expected p (atom i) = ∑' j, p.mass j * payoff j i := by
  rw [rows]; apply tsum_congr; intro j
  simp only [atom, ite_mul, one_mul, zero_mul, tsum_ite_eq]

private theorem price (p : ℕ+ → ℝ) (hp : ∀ i ∉ three, p i = 0) (i : ℕ+) :
    ∑' j, p j * payoff j i = p 1 * payoff 1 i + p 2 * payoff 2 i + p 3 * payoff 3 i := by
  rw [tsum_eq_sum (s := three) (fun j hj => by rw [hp j hj, zero_mul]), three_sum]

private theorem scalar (i : ℕ+) : (∑' j, optimal.mass j * payoff j i) =
    if i.val ≤ 3 then 0 else if i.val = 4 then 5 / 4 else 2 := by
  rw [price _ (fun _ h => off h)]
  have pos := i.pos
  by_cases h : i.val < 5
  · have cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      rcases (by omega : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4) with h | h | h | h
      · exact Or.inl (PNat.eq h)
      · exact Or.inr (Or.inl (PNat.eq h))
      · exact Or.inr (Or.inr (Or.inl (PNat.eq h)))
      · exact Or.inr (Or.inr (Or.inr (PNat.eq h)))
    rcases cases with rfl | rfl | rfl | rfl <;> norm_num [optimal, payoff]
  · have tail (j : ℕ+) (hj : j.val ≤ 3) : payoff j i = 2 := by
      unfold payoff; split_ifs <;> first | rfl | omega
    rw [tail 1 (by decide), tail 2 (by decide), tail 3 (by decide)]
    norm_num [optimal, show ¬ i.val ≤ 3 by omega, show i.val ≠ 4 by omega]

/-- **Payoff certificate against every opposing integer.**
Let the row player sample from the law with masses $1/4,1/2,1/4$ at $1,2,3$. Against a
fixed positive integer $j$, the expected row payoff is zero for $j\le3$, equals $5/4$ for
$j=4$, and equals two for $j\ge5$. In particular the tail of the infinite action set does
not require any finite truncation assumption.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 2.14, p. 52, asks for the solution. The exact
pure-action payoffs and the all-integer tail certificate are calculated here. -/
theorem certificate (j : ℕ+) : (∑' i, optimal.mass i * payoff i j) =
    if j.val ≤ 3 then 0 else if j.val = 4 then 5 / 4 else 2 := scalar j

private noncomputable abbrev gain (i : ℕ+) : ℝ :=
  if i.val ≤ 3 then 0 else if i.val = 4 then 5 / 4 else 2

private theorem mixed_gain (p : Law) : expected optimal p = ∑' i, p.mass i * gain i := by
  rw [transpose, rows, ← tsum_neg]; apply tsum_congr; intro i
  unfold gain; rw [← scalar i, ← mul_neg, ← tsum_neg]
  congr 1; apply tsum_congr; intro j; rw [skew i j]; ring

/-- **Exact return against any probability distribution.**
Suppose the row player uses the three-point law with probabilities $1/4,1/2,1/4$ at $1,2,3$.
Let the column player independently choose according to any countably additive law $q$ on
the positive integers. The expected row payoff is $5q_4/4+2(1-q_1-q_2-q_3-q_4)$. The last
parenthesis is the entire mass from five onward, including any infinite tail.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 2.14, p. 52, poses the value question; this
exact return formula for an arbitrary opponent is derived here. -/
theorem expected_against_law (q : Law) : expected optimal q =
    5 / 4 * q.mass 4 + 2 * (1 - q.mass 1 - q.mass 2 - q.mass 3 - q.mass 4) := by
  let d (i : ℕ+) := q.mass i * (2 - gain i)
  have finite (i : ℕ+) (hi : i ∉ insert 4 three) : d i = 0 := by
    have pos := i.pos
    have large : 4 < i.val := by
      by_contra! small
      apply hi
      simp only [three, Finset.mem_insert, Finset.mem_singleton]
      rcases (by omega : i.val = 4 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with v | v | v | v
      · exact Or.inl (PNat.eq v)
      · exact Or.inr (Or.inl (PNat.eq v))
      · exact Or.inr (Or.inr (Or.inl (PNat.eq v)))
      · exact Or.inr (Or.inr (Or.inr (PNat.eq v)))
    simp [d, gain, show ¬ i.val ≤ 3 by omega, show i.val ≠ 4 by omega]
  have hs : HasSum d (∑ i ∈ insert 4 three, d i) := hasSum_sum_of_ne_finset_zero finite
  have eq := ((q.total.mul_right 2).sub hs).tsum_eq
  rw [mixed_gain, ← show (fun i => q.mass i * 2 - d i) = (fun i => q.mass i * gain i) by
    funext i; dsimp [d]; ring, eq, Finset.sum_insert (by decide : (4 : ℕ+) ∉ three), three_sum]
  norm_num [d, gain]; ring

private theorem secures (p : Law) : 0 ≤ expected optimal p := by
  rw [mixed_gain]; apply tsum_nonneg; intro i
  apply mul_nonneg (p.nonneg _); unfold gain; split_ifs <;> norm_num

/-- **A saddle with value zero on all positive integers.**
With independent draws from arbitrary countably additive probability laws on the positive
integers, the law $s=(1/4,1/2,1/4,0,\ldots)$ guarantees at least zero as row and at most
zero as column, measured in row payoff. When both players use $s$ the expected payoff is
exactly zero. Neither player can improve by deviating to any other law, even of infinite support.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 2.14, p. 52, asks for the value and optimizers;
the zero value and these countably additive security guarantees are proved here. -/
theorem value_zero : expected optimal optimal = 0 ∧
    ∀ p : Law, expected p optimal ≤ 0 ∧ 0 ≤ expected optimal p := by
  refine ⟨by linarith [transpose optimal optimal], fun p => ⟨?_, secures p⟩⟩
  rw [transpose]; linarith [secures p]

private theorem unique_row (p : Law) (secure : ∀ q, 0 ≤ expected p q) : p = optimal := by
  have term (i : ℕ+) : 0 ≤ p.mass i * gain i := by
    apply mul_nonneg (p.nonneg _); unfold gain; split_ifs <;> norm_num
  have sums : Summable (fun i => p.mass i * gain i) := by
    apply (p.total.summable.mul_right 2).of_norm_bounded
    intro i; rw [Real.norm_eq_abs, abs_of_nonneg (term i)]
    apply mul_le_mul_of_nonneg_left _ (p.nonneg _); unfold gain; split_ifs <;> norm_num
  have zero : (∑' i, p.mass i * gain i) ≤ 0 := by
    have h := secure optimal
    rwa [transpose, mixed_gain, neg_nonneg] at h
  have vanishes (i : ℕ+) (hi : i ∉ three) : p.mass i = 0 := by
    have beyond : 3 < i.val := by
      by_contra! small
      have pos := i.pos
      apply hi; simp only [three, Finset.mem_insert, Finset.mem_singleton]
      rcases (by omega : i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with v | v | v
      · exact Or.inl (PNat.eq v)
      · exact Or.inr (Or.inl (PNat.eq v))
      · exact Or.inr (Or.inr (PNat.eq v))
    have pos : 0 < gain i := by
      unfold gain; rw [ite_eq_right (not_le_of_gt beyond)]; split <;> norm_num
    have le := (sums.le_tsum i (fun j _ => term j)).trans zero
    exact le_antisymm (le_of_not_gt fun h => (mul_pos h pos).not_ge le) (p.nonneg i)
  have mass : p.mass 1 + p.mass 2 + p.mass 3 = 1 := by
    calc _ = ∑ i ∈ three, p.mass i := (three_sum p.mass).symm
         _ = ∑' i, p.mass i := (tsum_eq_sum vanishes).symm
         _ = 1 := p.total.tsum_eq
  have test (i : ℕ+) := secure (atom i)
  simp only [pure_expected, price p.mass vanishes] at test
  have h₁ := test 1
  have h₂ := test 2
  have h₃ := test 3
  norm_num [payoff] at h₁ h₂ h₃
  apply Law.ext; funext i
  by_cases hi : i ∈ three
  · simp only [three, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> norm_num [optimal] <;> linarith
  · exact (vanishes i hi).trans (off hi).symm

/-- **The optimal strategy is unique for each player.**
Let $p$ be any countably additive probability law on the positive integers, not necessarily
finitely supported. It secures a nonnegative expected row payoff against every column law
if and only if it gives $1,2,3$ masses $1/4,1/2,1/4$ and vanishes elsewhere. The same
characterization holds for column laws securing a nonpositive expected row payoff against
every row law. The players draw independently.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 2.14, p. 52, asks for optimal strategies; the
exclusion of positive tail mass and uniqueness among all countably additive laws are proved here. -/
theorem optimal_iff (p : Law) :
    ((∀ q : Law, 0 ≤ expected p q) ↔ p = optimal) ∧
    ((∀ q : Law, expected q p ≤ 0) ↔ p = optimal) := by
  constructor
  · exact ⟨unique_row p, fun eq => eq ▸ secures⟩
  · refine ⟨fun h => unique_row p (fun q => ?_), fun eq => eq ▸ fun q => (value_zero.2 q).1⟩
    rw [transpose, neg_nonneg]; exact h q

end MathlibExt.GameTheory.NumberPicking
