/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Multiplicative approximation using promised threshold decisions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(1), p. 45. Vadhan asks for a polynomial-time implication under a
complexity-class assumption. The finite solver contract, bisection, and exact ceiling-logarithmic
comparison budget are proved here, not an unconditional machine-time result.
-/

@[expose] public section
namespace Complexity.PromiseApproximationSearch
open Finset

/-- **Promise solver for thresholded estimates.** Given a nonempty finite type of equally
likely coin strings and a natural-valued estimate $A$, a solver must return true at threshold
$k$ if at least two thirds of estimates reach $k$, and false if at most one third do. At
intermediate probabilities either answer is allowed, independently at different thresholds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(1), p. 45, asks how deterministic promise decision implies deterministic
approximation; the finite threshold contract is defined here. -/
def Resolves {R : Type*} [Fintype R] (A : R → ℕ) (Q : ℕ → Bool) : Prop :=
  ∀ k, let h := (univ.filter fun r ↦ k ≤ A r).card
       (2 * Fintype.card R ≤ 3 * h → Q k = true) ∧ (3 * h ≤ Fintype.card R → Q k = false)

/-- **Information from one promise answer.** Let an estimator on a finite nonempty uniform
coin space return $A$ with $A\le v$ and $bv\le aA$ on at least two thirds of the coins, for
natural scale factors $a,b$. A solver for its threshold promises can answer yes at $k$ only when
$k\le v$. At a positive $k$, a no answer implies $bv\le a(k-1)$. Neither implication needs
monotonicity of the solver outside the promise.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(1), p. 45, asks about a one-sided multiplicative approximation interval. The
integer threshold and predecessor bounds are proved here. -/
theorem threshold_info {R : Type*} [Fintype R] (A : R → ℕ) (Q : ℕ → Bool) (a b v : ℕ)
    (good : 2 * Fintype.card R ≤ 3 * (univ.filter fun r ↦ A r ≤ v ∧ b * v ≤ a * A r).card)
    (sol : Resolves A Q) (k : ℕ) : (Q k = true → k ≤ v) ∧
      (Q k = false → 0 < k → b * v ≤ a * (k - 1)) := by
  classical
  let G := univ.filter fun r ↦ A r ≤ v ∧ b * v ≤ a * A r
  let H := univ.filter fun r ↦ k ≤ A r
  change 2 * Fintype.card R ≤ 3 * G.card at good
  constructor
  · intro yes; by_contra! hv
    have hd : Disjoint G H := by
      refine disjoint_left.mpr fun r hr hs ↦ ?_
      have hu := (mem_filter.mp hr).2.1; have hl := (mem_filter.mp hs).2; omega
    have bound : G.card + H.card ≤ Fintype.card R := by
      rw [← card_union_of_disjoint hd]; exact card_le_univ _
    have no := (sol k).2 (by change 3 * H.card ≤ Fintype.card R; omega)
    simp_all
  · intro no kpos; by_contra! hv
    have sub : G ⊆ H := by
      intro r hr; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      by_contra! small
      have hh := (mem_filter.mp hr).2.2
      have le := Nat.mul_le_mul_left a (show A r ≤ k - 1 by omega); omega
    have le := card_le_card sub
    have yes := (sol k).1 (by change 2 * Fintype.card R ≤ 3 * H.card; omega)
    simp_all

/-- **Bounded bisection with a query count.** Given a threshold oracle and lower and upper
sentinels, query the integer midpoint and retain the upper half on yes, the lower half on no.
Stop when the sentinels are adjacent or the query budget is exhausted. Return the lower
sentinel and the number of oracle calls actually made. Neither sentinel is queried initially.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(1), p. 45, asks for a deterministic estimator; this finite bisection and the
accounting of calls are defined here. -/
def bisect (Q : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, l, _ => (l,0)
  | k + 1,l,u => if u ≤ l + 1 then (l,0) else
      let m := (l + u) / 2
      let z := if Q m then bisect Q k m u else bisect Q k l m
      (z.1,z.2 + 1)

private theorem invariant (Q : ℕ → Bool) (a b v : ℕ)
    (info : ∀ k, (Q k = true → k ≤ v) ∧ (Q k = false → 0 < k → b * v ≤ a * (k - 1)))
    (k l u : ℕ) (hlu : l < u) (width : u ≤ l + 2 ^ k) (lo : l ≤ v) (hi : b * v ≤ a * (u - 1)) :
    let z := bisect Q k l u
    z.1 ≤ v ∧ b * v ≤ a * z.1 ∧ z.2 ≤ k := by
  induction k generalizing l u with
  | zero =>
    have eq : u - 1 = l := by simp only [pow_zero] at width; omega
    exact ⟨lo,eq ▸ hi,le_rfl⟩
  | succ k ih =>
    rw [bisect]; split
    · rename_i stop; have eq : u - 1 = l := by omega
      exact ⟨lo,eq ▸ hi,by omega⟩
    · rename_i cont; simp only [pow_succ] at width
      let m := (l + u) / 2
      have lm : l < m := by dsimp [m]; omega
      have mu : m < u := by dsimp [m]; omega
      have wl : m ≤ l + 2 ^ k := by dsimp [m]; omega
      have wu : u ≤ m + 2 ^ k := by dsimp [m]; omega
      cases e : Q m with
      | false =>
        have h := ih l m lm wl lo ((info m).2 e (by omega))
        simp only [show Q ((l + u) / 2) = false from e, Bool.false_eq_true, ite_false]
        exact ⟨h.1,h.2.1,Nat.succ_le_succ h.2.2⟩
      | true =>
        have h := ih m u mu wu ((info m).1 e) hi
        simp only [show Q ((l + u) / 2) = true from e, ite_true]
        exact ⟨h.1,h.2.1,Nat.succ_le_succ h.2.2⟩

/-- **Deterministic recovery with no loss in the approximation factor.** For a target $v$
in $[0,U]$, suppose a natural-valued estimator on finite nonempty uniform coins gives values
in $[bv/a,v]$ with probability at least $2/3$, for integer ratio $a/b\ge1$ with $b>0$.
Bisection with any deterministic solver of the threshold promises returns $z$ satisfying
$z\le v$ and $bv\le az$, using at most $\lceil\log_2(U+1)\rceil$ oracle calls. In particular,
zero targets and thresholds not covered by the promise require no special reliability assumption.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(1), p. 45, asks for a polynomial-time consequence of derandomizing prBPP. The
finite reduction and rounded call bound are proved here; no machine time bound for a promise
solver is assumed or established. -/
theorem recover {R : Type*} [Fintype R] (A : R → ℕ) (Q : ℕ → Bool) {a b v U : ℕ}
    (ratio : b ≤ a) (bound : v ≤ U)
    (good : 2 * Fintype.card R ≤ 3 * (univ.filter fun r ↦ A r ≤ v ∧ b * v ≤ a * A r).card)
    (sol : Resolves A Q) :
    let z := bisect Q (Nat.clog 2 (U + 1)) 0 (U + 1)
    z.1 ≤ v ∧ b * v ≤ a * z.1 ∧ z.2 ≤ Nat.clog 2 (U + 1) := by
  apply invariant Q a b v (threshold_info A Q a b v good sol)
  · omega
  · simpa using Nat.le_pow_clog (by decide : 1 < 2) (U + 1)
  · omega
  · simpa using (Nat.mul_le_mul ratio bound)


/-- **Adaptive comparison scheme.** An internal node requests one integer threshold and
continues according to the returned bit. A leaf outputs an integer estimate. Each tree is
finite; subtrees may use entirely different later queries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(1), p. 45, asks about multiplicative approximation; this comparison model for
the exact-factor boundary is defined here. -/
inductive Comparisons where
  | answer (n : ℕ)
  | branch (threshold : ℕ) (yes no : Comparisons)

/-- **Reading an exact comparison tree.** A threshold $k$ receives yes precisely when
$k\le v$, where $v$ is the unknown integer. The result is the integer at the selected leaf.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(1), p. 45, motivates this finite model; the exact-response evaluator is
defined here. -/
def read (v : ℕ) : Comparisons → ℕ
  | .answer n => n
  | .branch k l r => if k ≤ v then read v l else read v r

/-- **Worst-case number of comparisons.** Count one request for each branching node on
the longest path from the root to any leaf; an immediate answer has depth zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(1), p. 45, asks for an efficient deterministic approximation; this depth is a
comparison count, not a machine running time. -/
def depth : Comparisons → ℕ
  | .answer _ => 0
  | .branch _ l r => max (depth l) (depth r) + 1

private def outputs : Comparisons → Finset ℕ
  | .answer v => {v}
  | .branch _ l r => outputs l ∪ outputs r

private lemma output_spec (t : Comparisons) : (outputs t).card ≤ 2 ^ (depth t) ∧
    ∀ v, read v t ∈ outputs t := by
  induction t with
  | answer n => simp [outputs,read,depth]
  | branch k l r hl hr =>
    refine ⟨?_,fun v ↦ ?_⟩
    · have left : 2 ^ (depth l) ≤ 2 ^ (max (depth l) (depth r)) :=
        Nat.pow_le_pow_right (by decide) (le_max_left ..)
      have right : 2 ^ (depth r) ≤ 2 ^ (max (depth l) (depth r)) :=
        Nat.pow_le_pow_right (by decide) (le_max_right ..)
      exact (card_union_le ..).trans (by simp only [depth,pow_succ]; omega)
    · by_cases h : k ≤ v <;> simp [read,outputs,h,hl.2,hr.2]

/-- **Sharp comparison depth in the exact case.** An adaptive tree that outputs $v$ for
every integer $0\le v\le U$ using exact threshold answers has worst-case depth at least
$\lceil\log_2(U+1)\rceil$. A factor-one threshold solver satisfying the finite contract
allows the preceding bisection to match this bound, so its comparison budget cannot be
improved uniformly over all factors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(1), p. 45, asks for the deterministic simulation; the matching lower bound for
exact finite comparison trees is proved here. -/
theorem exact_depth (U : ℕ) (t : Comparisons) (correct : ∀ v ≤ U, read v t = v) :
    Nat.clog 2 (U + 1) ≤ depth t := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have sub : range (U + 1) ⊆ outputs t := by
    intro v hv; have h := (output_spec t).2 v
    rwa [correct v (by simpa [Nat.lt_succ_iff] using mem_range.mp hv)] at h
  exact (by simpa using card_le_card sub : U + 1 ≤ (outputs t).card).trans (output_spec t).1

end Complexity.PromiseApproximationSearch
