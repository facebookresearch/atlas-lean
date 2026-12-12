/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Iacono's unified bound for binary search tree requests
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- The number of distinct requested keys strictly between two request positions. -/
def distinctKeysBetween {n : ℕ} (requests : List (Fin n))
    (earlier current : Fin requests.length) : ℕ :=
  ((Finset.univ.filter fun i => earlier < i ∧ i < current).image requests.get).card

/-- With `n` keys, the first request contributes `log₂(n + 2)`; the request at a later
position `i` contributes the minimum, over earlier request positions `j`, of
`log₂(w + |x_j − x_i| + 2)`, where `w` is the number of distinct keys requested strictly
between positions `j` and `i` and `|x_j − x_i|` is the distance between the requested keys in
key rank. -/
noncomputable def unifiedAccessCharge {n : ℕ} (requests : List (Fin n))
    (current : Fin requests.length) : ℝ := by
  classical
  exact if h : current.val = 0 then Real.logb 2 ((n + 2 : ℕ) : ℝ) else
    let candidate := fun j : Fin current.val =>
      let earlier : Fin requests.length := ⟨j.val, j.isLt.trans current.isLt⟩
      Real.logb 2
        ((distinctKeysBetween requests earlier current +
          Nat.dist (requests.get earlier).val (requests.get current).val + 2 : ℕ) : ℝ)
    haveI : Nonempty (Fin current.val) := ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩
    (Finset.univ.image candidate).min' (Finset.univ_nonempty.image candidate)

/-- **Iacono's unified bound.** For the finite request list `X` on `[n]`, the value is
the sum over its request positions of `log₂(n + 2)` at the first request and
`min_{t' < t} log₂(w(t', t) + |x_{t'} - x_t| + 2)` thereafter, where `w` counts
distinct keys in the open interval `(t', t)`. The empty list has the empty sum, zero.
As in `Serves`, keys are `Fin n`, representing source key `i.val + 1`; this relabeling
preserves key distances. Request positions are zero-based.

Sources: John Iacono, "Alternatives to Splay Trees with O(log n) Worst-Case Access Times",
SODA (2001); Mihai Bădoiu, Richard Cole, Erik D. Demaine and John Iacono,
"A Unified Access Bound on Comparison-Based Dynamic Dictionaries",
Theoretical Computer Science 382(2) (2007). -/
noncomputable def unifiedBound {n : ℕ} (requests : List (Fin n)) :
    {value : ℝ // value = ∑ current : Fin requests.length, unifiedAccessCharge requests current} :=
  ⟨_, rfl⟩

/-- **Latest positions before a request.** In the strict prefix before position $t$, keep
only the last position of each requested key. Later positions in this set correspond to keys
nearer the front of the recency list.

Source: Bădoiu, Cole, Demaine and Iacono, [§2, pp. 6–7](https://erikdemaine.org/papers/Unified_TCS/paper.pdf#page=6),
maintain one copy of each stored key and identify its working-set number with its position
in the concatenated recency list, with zero for the most recent key. Here only keys already
requested are represented. -/
def latestPositions {n : ℕ} (X : List (Fin n)) (t : Fin X.length) : Finset (Fin X.length) :=
  Finset.univ.filter fun j => j < t ∧ ∀ k, j < k → k < t → X.get k ≠ X.get j

private theorem latest_spec {n : ℕ} {X : List (Fin n)} {j t : Fin X.length} :
    j ∈ latestPositions X t ↔ j < t ∧ ∀ k, j < k → k < t → X.get k ≠ X.get j := by
  simp [latestPositions]

private theorem latest_after {n : ℕ} (X : List (Fin n)) {j t : Fin X.length} (hj : j < t) :
    ∃ k ∈ latestPositions X t, j ≤ k ∧ X.get k = X.get j := by
  let A := Finset.univ.filter fun k : Fin X.length => k < t ∧ X.get k = X.get j
  have mem : j ∈ A := by simp [A, hj]
  let k := A.max' ⟨j, mem⟩
  have hk := A.max'_mem ⟨j, mem⟩
  have spec : k < t ∧ X.get k = X.get j := (Finset.mem_filter.mp hk).2
  refine ⟨k, latest_spec.mpr ⟨spec.1, ?_⟩, A.le_max' j mem, spec.2⟩
  intro i hki hit heq
  have hi : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit, heq.trans spec.2⟩
  exact hki.not_ge (A.le_max' i hi)

private theorem latest_inj {n : ℕ} (X : List (Fin n)) (t : Fin X.length) :
    Set.InjOn X.get (latestPositions X t : Set (Fin X.length)) := by
  intro j hj k hk eq
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim ((latest_spec.mp hj).2 k h (latest_spec.mp hk).1 eq.symm)
  · exact h
  · exact False.elim ((latest_spec.mp hk).2 j h (latest_spec.mp hj).1 eq)

/-- **Distinct intervening keys are counted by later recency representatives.** At positions
$j,t$, count distinct requested keys at indices $i$ satisfying $j<i<t$. This equals the number
of last positions before $t$ strictly later than $j$. When $t\le j$, both counts are zero.

Source: Bădoiu, Cole, Demaine and Iacono, [§2, pp. 6–7](https://erikdemaine.org/papers/Unified_TCS/paper.pdf#page=6),
maintain one copy of each stored key and identify its working-set number with its position
in the concatenated recency list, with zero for the most recent key. The equality for arbitrary
positions follows by taking the last
occurrence of each intervening key. -/
theorem distinctKeysBetween_eq_recency {n : ℕ} (X : List (Fin n)) (j t : Fin X.length) :
    distinctKeysBetween X j t = ((latestPositions X t).filter (j < ·)).card := by
  let A := Finset.univ.filter fun i => j < i ∧ i < t
  let B := (latestPositions X t).filter (j < ·)
  have images : A.image X.get = B.image X.get := by
    ext y
    constructor
    · rintro hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hji, hit⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨k, hk, hik, eq⟩ := latest_after X hit
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hji.trans_le hik⟩, eq⟩
    · intro hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hlt, hjk⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_image.mpr ⟨k,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, (latest_spec.mp hlt).1⟩, rfl⟩
  change (A.image X.get).card = B.card
  rw [images]
  exact Finset.card_image_of_injOn fun _ hx _ hy =>
    latest_inj X t (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1

private def score {n : ℕ} (X : List (Fin n)) (j t : Fin X.length) : ℕ :=
  distinctKeysBetween X j t + Nat.dist (X.get j).val (X.get t).val + 2

private theorem charge_le {n : ℕ} (X : List (Fin n)) {j t : Fin X.length} (hj : j < t) :
    unifiedAccessCharge X t ≤ Real.logb 2 (score X j t) := by
  classical
  have ne : t.val ≠ 0 := by have := j.isLt; change j.val < t.val at hj; omega
  let cand (p : Fin t.val) := Real.logb 2 (score X ⟨p.val, p.isLt.trans t.isLt⟩ t)
  let A := Finset.univ.image cand
  have mem : cand ⟨j.val, hj⟩ ∈ A := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  simp only [unifiedAccessCharge, dite_eq_right ne]
  exact A.min'_le _ mem

private theorem charge_attained {n : ℕ} (X : List (Fin n)) (t : Fin X.length) (ht : 0 < t.val) :
    ∃ j < t, unifiedAccessCharge X t = Real.logb 2 (score X j t) := by
  classical
  let cand (p : Fin t.val) := Real.logb 2 (score X ⟨p.val, p.isLt.trans t.isLt⟩ t)
  let A := Finset.univ.image cand
  have : Nonempty (Fin t.val) := ⟨⟨0, ht⟩⟩
  have nonemp : A.Nonempty := Finset.univ_nonempty.image cand
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (A.min'_mem nonemp)
  refine ⟨⟨p.val, p.isLt.trans t.isLt⟩, p.isLt, ?_⟩
  simp only [unifiedAccessCharge, dite_eq_right ht.ne']
  exact hp.symm

/-- **The unified charge is attained on the recency list.** At each noninitial request there
is a minimizing earlier key at its most recent position. Its score is its zero-based recency
rank plus its key-rank distance from the current request plus two. The charge is the base-two
logarithm of that score. No earlier copy of the same key can improve it.

Sources:
- Bădoiu, Cole, Demaine and Iacono, [§2, pp. 6–7](https://erikdemaine.org/papers/Unified_TCS/paper.pdf#page=6),
  maintain one copy of each stored key and identify its working-set number with its position
  in the concatenated recency list, with zero for the most recent key. Their [pp. 3–5](https://erikdemaine.org/papers/Unified_TCS/paper.pdf#page=3) define the dynamic-dictionary bound;
  the minimum here is for the fixed-universe sequence convention, over previously seen keys.
- Bădoiu and Demaine, [pp. 1–2](https://erikdemaine.org/papers/Unified_LATIN2004/paper.pdf#page=1), credit Iacono (2001) with the unified
  property. Their working-set window includes the previous key itself; the present rank counts
  only distinct keys strictly after its last occurrence and strictly before the current request. -/
theorem unifiedAccessCharge_recency {n : ℕ} (X : List (Fin n)) (t : Fin X.length) (ht : 0 < t.val) :
    let cost := fun j => ((latestPositions X t).filter (j < ·)).card +
      Nat.dist (X.get j).val (X.get t).val + 2
    ∃ k ∈ latestPositions X t, unifiedAccessCharge X t = Real.logb 2 (cost k) ∧
      ∀ i ∈ latestPositions X t, cost k ≤ cost i := by
  intro cost
  have rank (i) : cost i = score X i t := by rw [score, distinctKeysBetween_eq_recency]
  obtain ⟨j, hj, hmin⟩ := charge_attained X t ht
  obtain ⟨k, hk, hjk, same⟩ := latest_after X hj
  have hle : cost k ≤ cost j := by
    dsimp only [cost]; rw [same]
    apply Nat.add_le_add_right; apply Nat.add_le_add_right
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => hjk.trans_lt h)
  have pos (i) : 0 < (cost i : ℝ) := by dsimp [cost]; positivity
  have raw (i) (hi : i < t) : unifiedAccessCharge X t ≤ Real.logb 2 (cost i) := by
    rw [rank]; exact charge_le X hi
  have eq : unifiedAccessCharge X t = Real.logb 2 (cost k) := by
    apply le_antisymm (raw _ (latest_spec.mp hk).1)
    rw [hmin, ← rank]
    exact Real.logb_le_logb_of_le (by norm_num) (pos _) (by exact_mod_cast hle)
  refine ⟨k, hk, eq, fun i hi => ?_⟩
  have logle := raw i (latest_spec.mp hi).1
  rw [eq, Real.logb_le_logb (by norm_num) (pos k) (pos i)] at logle
  exact_mod_cast logle

private theorem two_before {n : ℕ} (X : List (Fin n)) (j t : Fin X.length)
    (hg : j.val + 2 = t.val) : distinctKeysBetween X j t = 1 := by
  let mid : Fin X.length := ⟨j.val + 1, by have := t.isLt; omega⟩
  have single : Finset.univ.filter (fun i : Fin X.length => j < i ∧ i < t) = {mid} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.lt_def, Fin.ext_iff, mid]
    omega
  simp [distinctKeysBetween, single]

/-- **Two interleaved adjacent walks cost at most two bits per later request.** If the key
two positions back is at rank distance at most one, one intervening position contributes one
distinct key. Thus the current charge is at most $\log_2(1+1+2)=2$, regardless of the distance
from the immediately preceding request.

Source: Bădoiu, Cole, Demaine and Iacono, [pp. 3–6](https://erikdemaine.org/papers/Unified_TCS/paper.pdf#page=5),
give the rank-distance and working-set definitions and the interleaved example $X_3$.
Howat, Iacono and Morin, [§2, (1), p. 4](https://arxiv.org/pdf/1302.6914v1#page=4), exclude the first two
requests of each repeated cycle from the two-back argument. The exact two-bit bound is a
deduction for the
open-interval convention, allowing steps of either sign or zero. -/
theorem unifiedAccessCharge_le_two {n : ℕ} (X : List (Fin n)) (j t : Fin X.length)
    (hgap : j.val + 2 = t.val) (hnear : Nat.dist (X.get j).val (X.get t).val ≤ 1) :
    unifiedAccessCharge X t ≤ 2 := by
  have hj : j < t := by change j.val < t.val; omega
  have hscore : score X j t ≤ 4 := by rw [score, two_before X j t hgap]; omega
  calc _ ≤ Real.logb 2 (score X j t) := charge_le X hj
       _ ≤ Real.logb 2 (4 : ℝ) := Real.logb_le_logb_of_le (by norm_num)
         (by dsimp [score]; positivity) (by exact_mod_cast hscore)
       _ = 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]; norm_num

/-- **An explicit unified bound for two interleaved walks.** Let $X$ start with keys $a,b$
from a fixed universe of $n$ keys, followed by a tail of length $m$. If each request after the
first two is within one rank of the request two positions earlier, then
$$
\mathrm{UB}(X)\le \log_2(n+2)+\log_2(|a-b|+2)+2m.
$$
Each walk may move up one rank, move down one, or stay put. A wrap that violates the step
condition is not included. This is a sequence charge, not a search-tree running time.

Source: Bădoiu, Cole, Demaine and Iacono, [pp. 3–6](https://erikdemaine.org/papers/Unified_TCS/paper.pdf#page=5),
give the rank-distance and working-set definitions and the interleaved example $X_3$.
Howat, Iacono and Morin, [§2, (1), p. 4](https://arxiv.org/pdf/1302.6914v1#page=4), exclude the first two
requests of each repeated cycle from the two-back argument. The explicit inequality, including
the first-request
convention and the additive two in the score, is for the fixed sequence bound here. -/
theorem unifiedBound_interleaved_le {n : ℕ} (a b : Fin n) (tail : List (Fin n)) :
    let X := a :: b :: tail
    (∀ j t : Fin X.length, j.val + 2 = t.val → Nat.dist (X.get j).val (X.get t).val ≤ 1) →
      (unifiedBound X).val ≤ Real.logb 2 (n + 2 : ℕ) + Real.logb 2 (Nat.dist a.val b.val + 2 : ℕ) +
        2 * tail.length := by
  intro X near
  have hzero : unifiedAccessCharge X 0 = Real.logb 2 (n + 2 : ℕ) := by simp [unifiedAccessCharge]
  have first : distinctKeysBetween X 0 1 = 0 := by
    have e : (Finset.univ.filter fun i : Fin X.length => 0 < i ∧ i < 1) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        Fin.lt_def]
      change ¬ (0 < k.val ∧ k.val < 1); omega
    rw [distinctKeysBetween, e]; simp
  have hnext := charge_le X (j := 0) (t := 1) (by change (0 : ℕ) < 1; decide)
  rw [score, first, zero_add] at hnext
  have hsum : (∑ i : Fin tail.length, unifiedAccessCharge X i.succ.succ) ≤ ∑ _ : Fin tail.length,
      (2 : ℝ) := Finset.sum_le_sum fun i _ =>
    unifiedAccessCharge_le_two X i.castSucc.castSucc i.succ.succ rfl (near _ _ rfl)
  rw [(unifiedBound X).property]
  change (∑ i : Fin (tail.length + 2), unifiedAccessCharge X i) ≤ _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hzero]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  change unifiedAccessCharge X 1 ≤ Real.logb 2 (Nat.dist a.val b.val + 2 : ℕ) at hnext
  change _ + (unifiedAccessCharge X 1 + _) ≤ _
  linarith only [hnext, hsum]

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
