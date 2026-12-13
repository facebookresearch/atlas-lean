/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Equal interval sums in sequences with bounded gaps (Erdős Problem 1213)

`MathlibExt.NumberTheory.BoundedGapEqualIntervalSumsErdosProblem1213Wanted.HasEqualIntervalSums`
expresses equality of sums on distinct nonempty index intervals.
`MathlibExt.NumberTheory.BoundedGapEqualIntervalSumsErdosProblem1213Wanted.boundedGapEqualIntervalSums` (https://www.erdosproblems.com/1213)
asserts the existence of a threshold for `a₁, K ≥ 1`. The natural-valued prefix
`a 0, …, a (s - 1)` satisfies `0 < s`, `a 0 = a₁`, and strict increase with consecutive
gaps at most `K`. A last term beyond the threshold forces equal sums on distinct nonempty
intervals within the prefix. Only this finite prefix is constrained. The proof counts
intervals at several scales.

Source: T. F. Bloom, Erdős Problems, Problem #1213, https://www.erdosproblems.com/1213 (status
PROVED). UnsolvedMath record UM-30007254 (`EP-1213`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The sequence is `a 0, …, a (s - 1)` (indices shifted by one); intervals are nonempty ranges of
consecutive indices `[i, j]`. Compared with the formal-conjectures statement
`ErdosProblems/1213.lean` (equivalent; no code imported).

## Main results

* `MathlibExt.NumberTheory.BoundedGapEqualIntervalSumsErdosProblem1213Wanted.boundedGapEqualIntervalSums_holds` (https://www.erdosproblems.com/1213)
  proves the existence of the threshold.

## References

* T. F. Bloom, Erdős Problems, Problem #1213, https://www.erdosproblems.com/1213.
* N. Hegyvári, On consecutive sums in sequences, Acta Math. Hungar. 48 (1986), 193–200,
  https://doi.org/10.1007/BF01949064.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.BoundedGapEqualIntervalSumsErdosProblem1213Wanted

/-- Among the terms `a 0, …, a (s - 1)`, two distinct intervals of consecutive indices
`[i, j] ≠ [i', j']` have equal sums. -/
def HasEqualIntervalSums (a : ℕ → ℕ) (s : ℕ) : Prop :=
  ∃ i j i' j' : ℕ, i ≤ j ∧ j < s ∧ i' ≤ j' ∧ j' < s ∧ (i, j) ≠ (i', j') ∧
    ∑ t ∈ Finset.Icc i j, a t = ∑ t ∈ Finset.Icc i' j', a t

/-- Erdős Problem 1213: for all `a₁, K ≥ 1` there is `f(a₁, K)` such that every strictly
increasing integer sequence `a₁ = a 0 < a 1 < ⋯ < a (s - 1)` with gaps at most `K` and last term
greater than `f(a₁, K)` has two distinct intervals with equal sums. -/
def boundedGapEqualIntervalSums : Prop :=
  ∀ a₁ K : ℕ, 1 ≤ a₁ → 1 ≤ K → ∃ f : ℕ, ∀ (s : ℕ) (a : ℕ → ℕ), 0 < s → a 0 = a₁ →
    (∀ t, t + 1 < s → a t < a (t + 1) ∧ a (t + 1) ≤ a t + K) → f < a (s - 1) →
      HasEqualIntervalSums a s

private abbrev Candidates (m : ℕ) :=
  (k : Fin m) × (Fin (2 ^ (m + k.val)) × Fin (2 ^ (m - k.val)))

private def endpoints (m : ℕ) (p : Candidates m) : ℕ × ℕ :=
  let i := 2 ^ (m + p.1.val) + p.2.1.val
  (i, i + p.2.2.val)

private theorem scale_product (m k : ℕ) (hk : k ≤ m) :
    2 ^ (m + k) * 2 ^ (m - k) = 2 ^ (2 * m) := by
  rw [← pow_add]
  congr 1
  omega

private theorem candidates_card (m : ℕ) :
    Fintype.card (Candidates m) = m * 2 ^ (2 * m) := by
  classical
  simp only [Candidates, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  calc
    _ = ∑ _k : Fin m, 2 ^ (2 * m) := by
      apply Finset.sum_congr rfl
      intro k _
      exact scale_product m k.val (Nat.le_of_lt k.isLt)
    _ = _ := by simp

private theorem endpoints_injective (m : ℕ) : Function.Injective (endpoints m) := by
  intro p q hpq
  rcases p with ⟨k, x, y⟩
  rcases q with ⟨l, u, v⟩
  have hstart := congrArg Prod.fst hpq
  have hend := congrArg Prod.snd hpq
  change 2 ^ (m + k.val) + x.val = 2 ^ (m + l.val) + u.val at hstart
  have hkl : k = l := by
    apply Fin.ext
    have hx := x.isLt
    have hu := u.isLt
    apply le_antisymm
    · by_contra h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show m + l.val + 1 ≤ m + k.val by omega)
      rw [pow_succ] at hpow
      omega
    · by_contra h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show m + k.val + 1 ≤ m + l.val by omega)
      rw [pow_succ] at hpow
      omega
  subst l
  have hxu : x = u := Fin.ext (by omega)
  subst u
  have hyv : y = v := by
    apply Fin.ext
    change 2 ^ (m + k.val) + x.val + y.val =
      2 ^ (m + k.val) + x.val + v.val at hend
    omega
  subst v
  rfl

private theorem endpoints_bounds (m : ℕ) (p : Candidates m) :
    (endpoints m p).1 ≤ (endpoints m p).2 ∧
      (endpoints m p).2 < 3 * 2 ^ (m + p.1.val) ∧
      (endpoints m p).2 < 2 ^ (2 * m + 2) := by
  have hx := p.2.1.isLt
  have hy := p.2.2.isLt
  have hlen := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show m - p.1.val ≤ m + p.1.val by omega)
  have hr := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show m + p.1.val ≤ 2 * m by have := p.1.isLt; omega)
  have hpos : 0 < 2 ^ (2 * m) := Nat.pow_pos (by decide)
  have hfour : 2 ^ (2 * m + 2) = 4 * 2 ^ (2 * m) := by
    rw [pow_add]
    ring
  dsimp [endpoints]
  rw [hfour]
  omega

private theorem term_bound (a : ℕ → ℕ) (a₁ K s : ℕ) (hzero : a 0 = a₁)
    (hgap : ∀ t, t + 1 < s → a (t + 1) ≤ a t + K) (t : ℕ) (ht : t < s) :
    a t ≤ a₁ + K * t := by
  induction t with
  | zero => simp [hzero]
  | succ t ih =>
    have h := hgap t ht
    have hprev := ih (by omega)
    rw [Nat.mul_succ]
    omega

private theorem interval_bound (a : ℕ → ℕ) (a₁ K s m : ℕ)
    (hzero : a 0 = a₁) (hgap : ∀ t, t + 1 < s → a (t + 1) ≤ a t + K)
    (hs : 2 ^ (2 * m + 2) ≤ s) (p : Candidates m) :
    ∑ t ∈ Finset.Icc (endpoints m p).1 (endpoints m p).2, a t ≤
      (a₁ + 3 * K) * 2 ^ (2 * m) := by
  let r := 2 ^ (m + p.1.val)
  let l := 2 ^ (m - p.1.val)
  have hb := endpoints_bounds m p
  have hcard : (Finset.Icc (endpoints m p).1 (endpoints m p).2).card ≤ l := by
    rw [Nat.card_Icc]
    dsimp [endpoints, l]
    have := p.2.2.isLt
    omega
  have hprod : r * l = 2 ^ (2 * m) :=
    scale_product m p.1.val (Nat.le_of_lt p.1.isLt)
  have hl : l ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide)
    (by omega)
  calc
    _ ≤ ∑ _t ∈ Finset.Icc (endpoints m p).1 (endpoints m p).2, (a₁ + 3 * K * r) := by
      apply Finset.sum_le_sum
      intro t ht
      have hmem := Finset.mem_Icc.mp ht
      have ht' : t < s := by omega
      have ha := term_bound a a₁ K s hzero hgap t ht'
      have hmul := Nat.mul_le_mul_left K (show t ≤ 3 * r by dsimp [r]; omega)
      calc
        a t ≤ a₁ + K * t := ha
        _ ≤ a₁ + K * (3 * r) := Nat.add_le_add_left hmul _
        _ = _ := by ring
    _ = (Finset.Icc (endpoints m p).1 (endpoints m p).2).card * (a₁ + 3 * K * r) := by
      simp
    _ ≤ l * (a₁ + 3 * K * r) := Nat.mul_le_mul_right _ hcard
    _ = a₁ * l + 3 * K * (r * l) := by ring
    _ ≤ a₁ * 2 ^ (2 * m) + 3 * K * 2 ^ (2 * m) := by
      rw [hprod]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left a₁ hl) _
    _ = _ := by ring

/--
For all natural numbers $a_1, K \ge 1$ there is $f$ such that every strictly increasing sequence
$b_0 < b_1 < \dots < b_{s-1}$ of natural numbers with $s \ge 1$, $b_0 = a_1$, consecutive gaps
$b_{t+1} - b_t \le K$ and $b_{s-1} > f$ has two distinct intervals of consecutive indices with
equal sums. This answers Erdős Problem 1213 in the affirmative. As recorded in Erdős Problems,
Problem #1213, the problem was resolved in the affirmative by Hegyvári (1986, Acta Math. Hungar.
48), with an explicit bound $f(a_1, K) \ll a_1 e^{O(K)}$, which this declaration does not prove.
Source: T. F. Bloom, Erdős Problems, Problem #1213, https://www.erdosproblems.com/1213
(status PROVED); resolution: N. Hegyvári, On consecutive sums in sequences, Acta Math. Hungar. 48
(1986), 193–200, https://doi.org/10.1007/BF01949064.
-/
public theorem boundedGapEqualIntervalSums_holds : boundedGapEqualIntervalSums := by
  intro a₁ K _ha₁ _hK
  let m := a₁ + 3 * K + 2
  let n := 2 ^ (2 * m + 2)
  refine ⟨a₁ + K * n, ?_⟩
  intro s a hs hzero hgap hlast
  have hgap' : ∀ t, t + 1 < s → a (t + 1) ≤ a t + K := fun t ht => (hgap t ht).2
  have hs' : n ≤ s := by
    by_contra h
    have ha := term_bound a a₁ K s hzero hgap' (s - 1) (by omega)
    have hmul := Nat.mul_le_mul_left K (show s - 1 ≤ n by omega)
    omega
  classical
  let f : Candidates m → Fin ((a₁ + 3 * K) * 2 ^ (2 * m) + 1) := fun p =>
    ⟨∑ t ∈ Finset.Icc (endpoints m p).1 (endpoints m p).2, a t,
      Nat.lt_succ_of_le (interval_bound a a₁ K s m hzero hgap' hs' p)⟩
  have hcard : Fintype.card (Fin ((a₁ + 3 * K) * 2 ^ (2 * m) + 1)) <
      Fintype.card (Candidates m) := by
    rw [Fintype.card_fin, candidates_card]
    have hpos : 0 < 2 ^ (2 * m) := Nat.pow_pos (by decide)
    have hmul : m * 2 ^ (2 * m) =
        (a₁ + 3 * K) * 2 ^ (2 * m) + 2 * 2 ^ (2 * m) := by
      dsimp [m]
      ring
    rw [hmul]
    omega
  have hcollision := Fintype.not_injective_of_card_lt f hcard
  by_contra hnone
  apply hcollision
  intro p q hpq
  apply endpoints_injective m
  by_contra hpq'
  have hp := endpoints_bounds m p
  have hq := endpoints_bounds m q
  apply hnone
  refine ⟨(endpoints m p).1, (endpoints m p).2, (endpoints m q).1,
    (endpoints m q).2, hp.1, ?_, hq.1, ?_, hpq', ?_⟩
  · omega
  · omega
  · exact congrArg Fin.val hpq

end MathlibExt.NumberTheory.BoundedGapEqualIntervalSumsErdosProblem1213Wanted
