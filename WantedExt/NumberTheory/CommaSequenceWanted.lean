/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.NumberTheory.CommaSequence
public import MathlibExt.NumberTheory.Digits.CommaDangerFinal
public import MathlibExt.NumberTheory.Digits.CommaNotReachShift

namespace MetaMathlibExt

@[expose] public section

/-- **Comma sequences terminate in bases 3 to 633.** For every base $b$ with $3 \le b \le 633$
and every positive integer $v$, the comma sequence in base $b$ starting at $v$ terminates, that
is, there is no infinite comma sequence in base $b$ starting at $v$.

Source: Dougherty, *Comma Sequences*, JIS 28, lines 134–137. -/
public theorem_wanted commaSequence_terminates_of_base_le_633
    (b v : ℕ) (hb1 : 3 ≤ b) (hb2 : b ≤ 633) (hv : 0 < v) :
    IsCommaTerminating b v

open Classical in
/-- For `b ≥ 2` and `m ≥ 3`, the number `D(b)` of initial values in the danger interval
`[b^m - b², b^m)` whose base-`b` comma sequence never reaches `b^m` is independent of `m` and has
generating function `∑ D(b) t^b = (1 - t)⁻¹ (∑_{n ≥ 1} t^{n(n+3)/2} / (1 - t^n) - t²)`; stated
through the coefficient of `t^b`: `D(b) + 1 = #{(n, j) : n ≥ 1, j ≥ 0, n(n + 3)/2 + j n ≤ b}`. The
source states Theorem 2 for `m ≥ 2`, but it fails at `m = 2`: in base `3` the values `3` and `4` of
`[0, 9)` never reach `9` (from `3` the sequence is `3, 4`, and `4` has no comma successor), while
`D(3) = 1`.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Theorem 2 (`jis-2025-25.5.5-thm-2`). -/
public theorem_wanted commaDangerInterval_card_not_reach (b m : ℕ) (hb : 2 ≤ b) (hm : 3 ≤ m) :
    ((Finset.Ico (b ^ m - b ^ 2) (b ^ m)).filter fun v =>
        ∀ t, Relation.ReflTransGen (IsCommaSucc b) v t → t < b ^ m).card + 1 =
      ((Finset.Icc 1 b ×ˢ Finset.range (b + 1)).filter fun p =>
        p.1 * (p.1 + 3) / 2 + p.2 * p.1 ≤ b).card

/-- For each base `b ≥ 2` there are `L(b) > 0` and a threshold `K` such that, for `1 ≤ d < b`,
`0 < u ≤ b²` and `k ≥ K`, the comma map `(d, u, k) → (d', u', k')` depends on `k` only through
`k mod L(b)`.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Proposition 8 (`jis-2025-25.5.5-prop-8`). -/
public theorem_wanted commaIntervalStep_eventually_periodic (b : ℕ) (hb : 2 ≤ b) :
    ∃ L, 0 < L ∧ ∃ K, ∀ d u u' k k₂, 1 ≤ d → d < b → 0 < u → u ≤ b ^ 2 → K ≤ k → K ≤ k₂ →
      k % L = k₂ % L → (commaIntervalStep b d u k u' ↔ commaIntervalStep b d u k₂ u')

/-- For `b ≥ 2`, all base-`b` comma sequences with positive initial values terminate if and only if
`G_b'` has no cycle.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Proposition 11 (`jis-2025-25.5.5-prop-11`). -/
public theorem_wanted commaTerminating_iff_no_cycle (b : ℕ) (hb : 2 ≤ b) :
    (∀ v, 0 < v → IsCommaTerminating b v) ↔
      ¬ ∃ x, Relation.TransGen (commaReducedGraphEdge b) x x

/-- For `b ≥ 2`, if no vertex `(d, u, 0)` of `G_b'` lies on a cycle, all base-`b` comma sequences
with positive initial values terminate.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Proposition 12 (`jis-2025-25.5.5-prop-12`). -/
public theorem_wanted commaTerminating_of_no_cycle_through_zero (b : ℕ) (hb : 2 ≤ b)
    (h : ∀ d u, ¬ Relation.TransGen (commaReducedGraphEdge b) (d, u, 0) (d, u, 0)) :
    ∀ v, 0 < v → IsCommaTerminating b v

/-- For `b ≥ 3` and `y > 0`, writing `overline{(x, y)}_c = c^k - c² + x c + y` (the base-`c` numeral
`(c - 1, …, c - 1, x, y)_c` with `k` digits), `overline{(x, y)}_{b-1}` has comma successor
`overline{(r, s)}_{b-1}` in base `b - 1` if and only if `overline{(x + 1, y)}_b` has comma successor
`overline{(r + 1, s)}_b` in base `b`. Stated for `k ≥ 3`, so that the leading digit is `c - 1` as
the proof uses; the paper's standing `k ≥ 2` fails at `k = 2`: for `b = 4`, `x = 0`, `y = 1`,
`r = 1`, `s = 2`, the base-`3` successor of `1` is `5 = overline{(1, 2)}_3`, but the base-`4`
successor of `5 = overline{(1, 1)}_4` is `11`, not `10 = overline{(2, 2)}_4`.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Lemma 14 (`jis-2025-25.5.5-lem-14`). -/
public theorem_wanted commaSucc_overline_iff (b k x y r s : ℕ) (hb : 3 ≤ b) (hk : 3 ≤ k)
    (hx : x < b - 1) (hy : 0 < y) (hyb : y < b - 1) (hr : r < b - 1) (hs : s < b - 1) :
    IsCommaSucc (b - 1) ((b - 1) ^ k - (b - 1) ^ 2 + x * (b - 1) + y)
        ((b - 1) ^ k - (b - 1) ^ 2 + r * (b - 1) + s) ↔
      IsCommaSucc b (b ^ k - b ^ 2 + (x + 1) * b + y) (b ^ k - b ^ 2 + (r + 1) * b + s)


open Classical in
/-- For `b ≥ 3`, the elements of `I_k(b)` (`k ≥ 3`) not covered by the injection of Lemma 15 are in
bijection with the representations `b = T(i) - T(j)`, `i > j ≥ 1`, as a difference of two positive
triangular numbers `T(n) = n(n + 1)/2`; stated as equality of cardinalities.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Lemma 16 (`jis-2025-25.5.5-lem-16`). -/
public theorem_wanted commaNotReach_uncovered_card (b k : ℕ) (hb : 3 ≤ b) (hk : 3 ≤ k) :
    let notReach : ℕ → ℕ → Prop := fun c v =>
      c ^ k - c ^ 2 ≤ v ∧ v < c ^ k ∧ ∀ t, Relation.ReflTransGen (IsCommaSucc c) v t → t < c ^ k
    ((Finset.Ico (b ^ k - b ^ 2) (b ^ k)).filter fun w => notReach b w ∧
        ¬ ∃ r < b - 1, ∃ s < b - 1, notReach (b - 1) ((b - 1) ^ k - (b - 1) ^ 2 + r * (b - 1) + s) ∧
          w = b ^ k - b ^ 2 + (r + 1) * b + s).card =
      ((Finset.range (b + 1) ×ˢ Finset.range (b + 1)).filter fun p =>
        1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 * (p.1 + 1) / 2 - p.2 * (p.2 + 1) / 2 = b).card

end

end MetaMathlibExt
