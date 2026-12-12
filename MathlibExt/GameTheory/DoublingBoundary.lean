/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# The integer game with a doubling boundary

**The unique optimal law is uniform on one, two and four.**
Two independent positive integers are chosen. The larger pick earns a unit unless it exceeds
twice the smaller, in which case it loses a unit. Ties pay zero. Each player has the same
unique optimal probability law, even when all countably additive laws are allowed.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.22, p. 54, and Appendix D, p. 351. The sketch
reduces to the three-action cycle on $1,2,4$. The explicit payoff certificate for all other
integers and the proof of uniqueness on the full space of probability laws are given here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.DoublingBoundary

/-- **Row payoff with equality at the doubling boundary.**
Let $x,y$ be the positive integer choices of row and column, respectively. When $x=y$ the
payoff is zero. For unequal choices, the larger picker receives one from the smaller if the
larger is at most twice the smaller; otherwise the payment runs the other way.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.22, p. 54, gives the payoff including equality
at twice the smaller number. The order tests below encode that rule. -/
def payoff (x y : ℕ+) : ℝ :=
  if x.val = y.val then 0 else if x.val < y.val then (if y.val ≤ 2 * x.val then -1 else 1)
  else if x.val ≤ 2 * y.val then 1 else -1

/-- **Independent mixed payoff over all pairs of positive integers.**
For arbitrary countably additive probability mass functions $p,q$ on the positive integers,
the row player's expected payoff is the sum over all pairs $(x,y)$ of the signed payoff
weighted by the product $p(x)q(y)$. The sum converges absolutely, without a support cutoff.
Column receives the negative of this expectation.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.22, p. 54, poses the game. The countable
product expectation and its absolute convergence are justified here. -/
noncomputable def expected (p q : PMF ℕ+) : ℝ :=
  ∑' z : ℕ+ × ℕ+, (p z.1).toReal * (q z.2).toReal * payoff z.1 z.2

private theorem bound (x y : ℕ+) : |payoff x y| ≤ 1 := by unfold payoff; split_ifs <;> norm_num

private theorem skew (x y : ℕ+) : payoff x y = -payoff y x := by
  unfold payoff; split_ifs <;> norm_num <;> omega

private theorem total (p : PMF ℕ+) : HasSum (fun x => (p x).toReal) 1 := by
  apply (ENNReal.summable_toReal p.tsum_coe_ne_top).hasSum_iff.mpr
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

private theorem summable_pair (p q : PMF ℕ+) :
    Summable (fun z : ℕ+ × ℕ+ => (p z.1).toReal * (q z.2).toReal * payoff z.1 z.2) := by
  apply ((total p).summable.mul_of_nonneg (total q).summable
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)).of_norm_bounded
  rintro ⟨x, y⟩; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (bound x y)

private theorem transpose (p q : PMF ℕ+) : expected p q = -expected q p := by
  unfold expected
  rw [← (Equiv.prodComm ℕ+ ℕ+).tsum_eq
    (fun z : ℕ+ × ℕ+ => (q z.1).toReal * (p z.2).toReal * payoff z.1 z.2), ← tsum_neg]
  apply tsum_congr; rintro ⟨x, y⟩
  change _ = -((q y).toReal * (p x).toReal * payoff y x); rw [skew x y]; ring

-- Sum first over columns, leaving the row distribution outside.
private theorem rows (p q : PMF ℕ+) : expected p q =
    ∑' x, (p x).toReal * ∑' y, (q y).toReal * payoff x y := by
  rw [expected, (summable_pair p q).tsum_prod]; apply tsum_congr; intro x
  rw [← tsum_mul_left]; apply tsum_congr; intro y; exact mul_assoc ..

private theorem against_pure (p : PMF ℕ+) (j : ℕ+) :
    expected p (PMF.pure j) = ∑' i, (p i).toReal * payoff i j := by
  rw [rows]; apply tsum_congr; intro i
  simp [PMF.pure_apply, apply_ite ENNReal.toReal, ite_mul, tsum_ite_eq]

private abbrev cycle : Finset ℕ+ := {1, 2, 4}

/-- **The uniform law on the three cyclic actions.**
This probability mass function on the positive integers assigns $1/3$ to each of $1,2,4$
and zero to every other integer.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Appendix D, p. 351, reduces Exercise 2.22 to the cycle
on these three actions. The equal-mass law is constructed here and proved optimal below. -/
noncomputable def optimal : PMF ℕ+ :=
  let s : Finset ℕ+ := {1, 2, 4}
  PMF.ofFinset (fun i => if i ∈ s then 1 / 3 else 0) s
    (by
      simp only [one_div, Finset.sum_ite_mem, le_refl, inf_of_le_left, Finset.sum_const,
        nsmul_eq_mul]
      rw [show s.card = 3 by decide]; norm_num [ENNReal.mul_inv_cancel])
    (fun _ h => by simp [h])

private theorem weight (i : ℕ+) : (optimal i).toReal = if i ∈ cycle then 1 / 3 else 0 := by
  change (if i ∈ cycle then (1 / 3 : ENNReal) else 0).toReal = _; split <;> norm_num

private theorem supported (p : PMF ℕ+) (hp : ∀ i ∉ cycle, (p i).toReal = 0) (f : ℕ+ → ℝ) :
    (∑' i, (p i).toReal * f i) = (p 1).toReal * f 1 + (p 2).toReal * f 2 + (p 4).toReal * f 4 := by
  rw [tsum_eq_sum (s := cycle) (fun i h => by rw [hp i h, zero_mul])]
  simp [cycle, Finset.sum_insert, show (1 : ℕ+) ≠ 2 by decide, show (1 : ℕ+) ≠ 4 by decide,
    show (2 : ℕ+) ≠ 4 by decide, add_assoc]

private noncomputable abbrev price (i : ℕ+) : ℝ :=
  if i ∈ cycle then 0 else if i.val ≤ 8 then 1 / 3 else 1

private theorem prices (j : ℕ+) : (∑' i, (optimal i).toReal * payoff i j) = price j := by
  rw [supported optimal (fun i h => by simp [weight, h])]; simp only [weight]
  by_cases h : j.val ≤ 8
  · obtain ⟨y, hy⟩ := j
    change y ≤ 8 at h
    interval_cases y <;> norm_num [cycle, price, payoff]
  · have tail (i : ℕ+) (hi : i.val ≤ 4) : payoff i j = 1 := by
      change (if i.val = j.val then (0 : ℝ) else if i.val < j.val then
        (if j.val ≤ 2 * i.val then -1 else 1) else if i.val ≤ 2 * j.val then 1 else -1) = 1
      rw [ite_eq_right (by omega : i.val ≠ j.val), ite_eq_left (by omega : i.val < j.val),
        ite_eq_right (by omega : ¬ j.val ≤ 2 * i.val)]
    have outside : j ∉ cycle := by
      have m (z : ℕ+) (hz : z ∈ cycle) : z.val ≤ 4 := by
        simp only [cycle, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> decide
      exact fun hmem => h (le_trans (m _ hmem) (by decide))
    rw [show price j = 1 by unfold price; rw [ite_eq_right outside, ite_eq_right h],
      tail 1 (by decide), tail 2 (by decide), tail 4 (by decide)]
    norm_num [cycle]

/-- **The payoff against every pure opposing choice.**
If row uses the uniform law on $1,2,4$ and column chooses the positive integer $j$, row
receives zero in expectation on those three choices, $1/3$ at $3$ and at $5,6,7,8$, and one
at every $j\ge9$. This includes both the exact double $8$ of the largest support point and
the first integer above that boundary.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.22, p. 54; Appendix D, p. 351, identifies
the reduced cycle. The stated numerical payoffs for the missing action and tail are proved here. -/
theorem pure_certificate (j : ℕ+) : expected optimal (PMF.pure j) =
    if j ∈ ({1, 2, 4} : Finset ℕ+) then 0 else if j.val ≤ 8 then 1 / 3 else 1 := by
  rw [against_pure]; exact prices j

/-- **Exact payoff against any countably additive opponent.**
Against any independent law $q$ on the positive integers, the uniform law on $1,2,4$ earns
the $q$-weighted mean of the pure certificate: zero on $1,2,4$, one third on all other
positive integers up to eight, and one above eight. No finite-support assumption is needed.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.22, p. 54, and Appendix D, p. 351, supply
the game and reduced cycle. The countable-payoff identity is proved here. -/
theorem mixed_certificate (q : PMF ℕ+) : expected optimal q =
    ∑' j, (q j).toReal *
      (if j ∈ ({1, 2, 4} : Finset ℕ+) then 0 else if j.val ≤ 8 then 1 / 3 else 1) := by
  rw [transpose, rows, ← tsum_neg]; apply tsum_congr; intro j
  change _ = (q j).toReal * price j
  rw [← prices j, ← mul_neg, ← tsum_neg]
  congr 1; apply tsum_congr; intro i; rw [skew j i]; ring

private theorem price_nonneg (i : ℕ+) : 0 ≤ price i := by unfold price; split_ifs <;> norm_num

private theorem security (q : PMF ℕ+) : 0 ≤ expected optimal q := by
  rw [mixed_certificate]
  exact tsum_nonneg fun i => mul_nonneg ENNReal.toReal_nonneg (price_nonneg i)

/-- **Zero value and optimal play against arbitrary mixed opponents.**
For independent countably additive choices of positive integers, the uniform law on $1,2,4$
secures at least zero in the row role and at most zero in the column role, in row-payoff
units. If both players use that law their expected payoff is zero.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.22, p. 54, asks for optimal play; Appendix D,
p. 351, gives the cycle reduction. The saddle inequalities on the full domain are proved here. -/
theorem value_zero : expected optimal optimal = 0 ∧ ∀ p : PMF ℕ+,
    0 ≤ expected optimal p ∧ expected p optimal ≤ 0 := by
  refine ⟨by linarith [transpose optimal optimal], fun p => ⟨security p, ?_⟩⟩
  rw [transpose, neg_nonpos]; exact security p

private theorem weighted_sum (q : PMF ℕ+) : Summable fun i => (q i).toReal * price i := by
  apply (total q).summable.of_norm_bounded
  intro i; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (price_nonneg i))]
  apply mul_le_of_le_one_right ENNReal.toReal_nonneg; unfold price; split_ifs <;> norm_num

private noncomputable abbrev outsideMass (q : PMF ℕ+) (i : ℕ+) : ℝ :=
  if i ∈ cycle then 0 else (q i).toReal

private theorem outside_sum (q : PMF ℕ+) : Summable (outsideMass q) := by
  apply (total q).summable.of_norm_bounded
  intro i; unfold outsideMass; split <;> simp [Real.norm_eq_abs, ENNReal.toReal_nonneg]

/-- **A quantitative bound on mass outside the cycle.**
For every countably additive law $q$ of the column player's positive integer, its total mass
off $1,2,4$ is at most three times the expected payoff to a row player independently using
the uniform law on $1,2,4$. Thus a column player conceding at most $\varepsilon\ge0$ to that
opponent can assign at most $3\varepsilon$ outside those three integers.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.22, p. 54, and Appendix D, p. 351, for the
game and its three-action reduction; the quantitative concentration bound is proved here. -/
theorem outside_mass_le (q : PMF ℕ+) :
    (∑' i : ℕ+, if i ∈ ({1, 2, 4} : Finset ℕ+) then 0 else (q i).toReal) ≤
      3 * expected optimal q := by
  rw [mixed_certificate, ← tsum_mul_left]
  apply (outside_sum q).tsum_le_tsum _ ((weighted_sum q).mul_left 3)
  intro i
  unfold outsideMass price; split_ifs <;> linarith [ENNReal.toReal_nonneg (a := q i)]

private theorem unique_row (p : PMF ℕ+) (h : ∀ q, 0 ≤ expected p q) : p = optimal := by
  have noTail : (∑' i, outsideMass p i) ≤ 0 := by
    have v := h optimal
    rw [transpose] at v
    linarith [outside_mass_le p]
  have hp (i : ℕ+) (hi : i ∉ cycle) : (p i).toReal = 0 := by
    have le := (outside_sum p).le_tsum i (fun j _ => by
      unfold outsideMass; split <;> positivity)
    rw [show outsideMass p i = (p i).toReal by simp [outsideMass, hi]] at le
    exact le_antisymm (le.trans noTail) ENNReal.toReal_nonneg
  have mass : (p 1).toReal + (p 2).toReal + (p 4).toReal = 1 := by
    simpa using (supported p hp (fun _ => 1)).symm.trans (by simpa using (total p).tsum_eq)
  have reply (i : ℕ+) := h (PMF.pure i)
  simp only [against_pure, supported p hp] at reply
  have h₁ := reply 1
  have h₂ := reply 2
  have h₄ := reply 4
  norm_num [payoff] at h₁ h₂ h₄
  apply PMF.ext; intro i
  apply (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top i) (optimal.apply_ne_top i)).mp
  rw [weight]; split_ifs with inside
  · simp only [cycle, Finset.mem_insert, Finset.mem_singleton] at inside
    rcases inside with rfl | rfl | rfl <;> linarith
  · exact hp i inside

/-- **Unique optimal probability law for each role.**
For any countably additive law $p$ on the positive integers, row guarantees at least zero
against every independent column law exactly when $p$ is uniform on $1,2,4$. Likewise,
column guarantees a row payoff of at most zero against every independent row law exactly
when column uses that same distribution. These statements include infinite-support deviations.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.22, p. 54, asks for the unique optimizer.
Appendix D, p. 351, reduces to the cycle on $1,2,4$. The proof here excludes every off-cycle
mass by its positive payoff against the uniform law, then forces equal weights on the cycle. -/
theorem optimal_iff (p : PMF ℕ+) :
    ((∀ q : PMF ℕ+, 0 ≤ expected p q) ↔ p = optimal) ∧
    ((∀ q : PMF ℕ+, expected q p ≤ 0) ↔ p = optimal) := by
  refine ⟨⟨unique_row p, fun e => e ▸ security⟩, ⟨fun h => unique_row p (fun q => ?_), ?_⟩⟩
  · rw [transpose, neg_nonneg]; exact h q
  · rintro rfl q; exact (value_zero.2 q).2

/-- **The scope of the two dominance comparisons.**
For every positive integer $x>4$, row choice one earns at least as much as $x$ against
every positive column choice. It earns strictly more against one but ties against two.
Choice four weakly dominates three on columns $1$ through $4$, with strict improvement
against three. This latter comparison does not extend to all columns: it reverses at seven.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Appendix D, p. 351, sketches successive deletions for
Exercise 2.22. The weak inequalities, explicit ties and counterexample outside the reduced
game are checked here; pointwise strict dominance is not needed. -/
theorem dominance_bounds :
    (∀ x : ℕ+, 4 < x.val → (∀ y, payoff x y ≤ payoff 1 y) ∧
      payoff x 1 < payoff 1 1 ∧ payoff x 2 = payoff 1 2) ∧
    (∀ y : ℕ+, y.val ≤ 4 → payoff 3 y ≤ payoff 4 y) ∧
      payoff 3 3 < payoff 4 3 ∧ payoff 4 7 < payoff 3 7 := by
  constructor
  · intro x hx
    have far (a b : ℕ+) (h : 2 * a.val < b.val) : payoff a b = 1 := by
      have lt : a.val < b.val := by omega
      simp only [payoff, ite_eq_right lt.ne, ite_eq_left lt, ite_eq_right (not_le_of_gt h)]
    have e₁ : payoff x 1 = -1 := by rw [skew, far 1 x (by change 2 < x.val; omega)]
    have e₂ : payoff x 2 = -1 := by rw [skew, far 2 x (by exact hx)]
    refine ⟨?_, by rw [e₁]; norm_num [payoff], by rw [e₂]; norm_num [payoff]⟩
    intro y
    have pos := y.pos
    rcases (by omega : y.val = 1 ∨ y.val = 2 ∨ 2 < y.val) with one | two | big
    · obtain rfl : y = 1 := PNat.eq one; rw [e₁]; norm_num [payoff]
    · obtain rfl : y = 2 := PNat.eq two; rw [e₂]; norm_num [payoff]
    · rw [far 1 y big]; exact (le_abs_self _).trans (bound x y)
  · refine ⟨?_, by norm_num [payoff], by norm_num [payoff]⟩
    rintro ⟨y, hy⟩ le; change y ≤ 4 at le
    interval_cases y <;> norm_num [payoff]

end MathlibExt.GameTheory.DoublingBoundary
