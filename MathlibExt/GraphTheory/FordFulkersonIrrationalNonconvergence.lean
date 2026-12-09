/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Irrational Ford–Fulkerson nonconvergence

Defines residual augmenting paths and bottleneck augmentation steps. An eight-vertex network
whose three special arcs have capacities 1, (√5 − 1)/2 and 1, with all other positive-capacity
arcs of capacity 10, admits a run of bottleneck augmentations whose flow values converge
geometrically to a limit below the value of a feasible comparison flow.

## References

* L. R. Ford Jr. and D. R. Fulkerson, *Flows in Networks*, Princeton University Press, 1962,
  Ch. I, §5–8, `https://doi.org/10.1515/9781400875184`.
* U. Zwick, "The smallest networks on which the Ford–Fulkerson maximum flow procedure may fail
  to terminate", *Theoretical Computer Science* 148(1) (1995), 165–170,
  `https://doi.org/10.1016/0304-3975(95)00022-O`.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.FordFulkersonIrrationalNonconvergenceWanted

open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

/-- An augmenting path for `f`: a simple walk `vv 0, …, vv n` from `s` to `t` whose every
step is residual, i.e. has spare forward capacity or positive backward flow. -/
def IsAugmentingPath {V : Type*} (cap f : V → V → ℝ) (s t : V) (n : ℕ) (vv : ℕ → V) : Prop :=
  vv 0 = s ∧ vv n = t ∧
  (∀ i, i < n →
    f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1)) ∨ 0 < f (vv (i + 1)) (vv i)) ∧
  ∀ i j, i ≤ n → j ≤ n → vv i = vv j → i = j

/-- Residual capacity usable at step `i` of the walk: the spare forward capacity when the
step is forward-residual, otherwise the backward flow available for cancellation. -/
noncomputable def resGap {V : Type*} (cap f : V → V → ℝ) (vv : ℕ → V) (i : ℕ) : ℝ :=
  if f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1))
  then cap (vv i) (vv (i + 1)) - f (vv i) (vv (i + 1))
  else f (vv (i + 1)) (vv i)

/-- For each arc `(a,b)`, add `δ` once if one of the first `n` steps goes from `a` to `b` with spare
forward capacity. Otherwise subtract `δ` once if one goes from `b` to `a` with no spare forward
capacity on `(b,a)`. Leave every other arc unchanged. -/
noncomputable def augmentFlow {V : Type*} [DecidableEq V] (vv : ℕ → V) (n : ℕ)
    (cap f : V → V → ℝ) (δ : ℝ) : V → V → ℝ := fun a b =>
  if ∃ i, i < n ∧ vv i = a ∧ vv (i + 1) = b ∧
      f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1)) then f a b + δ
  else if ∃ i, i < n ∧ vv i = b ∧ vv (i + 1) = a ∧
      ¬ f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1)) then f a b - δ
  else f a b

/-- One Ford–Fulkerson augmentation step: `f'` is `f` augmented along some augmenting path
by exactly the bottleneck residual capacity of that path. -/
def IsFFStep {V : Type*} [DecidableEq V] (cap : V → V → ℝ) (s t : V)
    (f f' : V → V → ℝ) : Prop :=
  ∃ (n : ℕ) (vv : ℕ → V) (δ : ℝ),
    IsAugmentingPath cap f s t n vv ∧
    0 < δ ∧
    (∀ i, i < n → δ ≤ resGap cap f vv i) ∧
    (∃ i, i < n ∧ δ = resGap cap f vv i) ∧
    f' = augmentFlow vv n cap f δ

private noncomputable def ratio : ℝ := -Real.goldenConj

private lemma ratio_spec : 0 < ratio ∧ ratio < 1 ∧ ratio ^ 2 + ratio = 1 := by
  refine ⟨neg_pos.mpr Real.goldenConj_neg, ?_, ?_⟩
  · dsimp only [ratio]
    linarith [Real.neg_one_lt_goldenConj]
  · dsimp only [ratio]
    rw [neg_sq, Real.goldenConj_sq]
    ring

private lemma ratio_irrational : Irrational ratio :=
  Real.goldenConj_irrational.neg

private noncomputable def capacity (r : ℝ) (u v : Fin 8) : ℝ :=
  match u.val, v.val with
  | 1, 2 => 1
  | 3, 4 => r
  | 5, 6 => 1
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 7 | 2, 7 | 4, 7 | 6, 7
    | 1, 4 | 1, 6 | 3, 5 | 5, 3 | 3, 6 | 5, 1 => 10
  | _, _ => 0

private noncomputable def state (r x y z : ℝ) (u v : Fin 8) : ℝ :=
  let a := (1 + r - x - y) / 2
  let b := (1 - x - z) / 2
  let c := (r - y - z) / 2
  match u.val, v.val with
  | 1, 2 => x
  | 3, 4 => y
  | 5, 6 => z
  | 0, 1 => 1
  | 0, 3 => r
  | 2, 7 => 1 + c
  | 4, 7 => r + b
  | 0, 2 => a + b
  | 0, 4 => c
  | 1, 4 | 3, 5 | 6, 7 => a
  | 1, 6 | 5, 3 => b
  | 3, 6 | 5, 1 => c
  | _, _ => 0

private lemma capacity_nonneg (r : ℝ) (hr : 0 ≤ r) : ∀ u v, 0 ≤ capacity r u v := by
  intro u v
  fin_cases u <;> fin_cases v <;> norm_num [capacity]; exact hr

private lemma state_nonneg (r x y z : ℝ) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : x + y ≤ 1 + r) (hxz : x + z ≤ 1) (hyz : y + z ≤ r) :
    ∀ u v, 0 ≤ state r x y z u v := by
  intro u v
  fin_cases u <;> fin_cases v <;> norm_num [state] <;> linarith

private lemma state_le_capacity (r x y z : ℝ) (hr1 : r ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxz : x + z ≤ 1) (hyz : y + z ≤ r) :
    ∀ u v, state r x y z u v ≤ capacity r u v := by
  intro u v
  fin_cases u <;> fin_cases v <;> norm_num [state, capacity] <;> linarith

private lemma state_conserved (r x y z : ℝ) :
    ∀ v : Fin 8, v ≠ 0 → v ≠ 7 →
      ∑ u : Fin 8, state r x y z u v = ∑ w : Fin 8, state r x y z v w := by
  intro v hs ht
  fin_cases v
  · exact (hs rfl).elim
  · norm_num [state, Fin.sum_univ_succ]; ring
  · norm_num [state, Fin.sum_univ_succ]; ring
  · norm_num [state, Fin.sum_univ_succ]; ring
  · norm_num [state, Fin.sum_univ_succ]; ring
  · norm_num [state, Fin.sum_univ_succ]; ring
  · norm_num [state, Fin.sum_univ_succ]; ring
  · exact (ht rfl).elim

private lemma state_feasible (r x y z : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : x + y ≤ 1 + r) (hxz : x + z ≤ 1) (hyz : y + z ≤ r) :
    IsFeasibleFlow (capacity r) 0 7 (state r x y z) :=
  ⟨state_nonneg r x y z hr hx hy hz hxy hxz hyz,
    state_le_capacity r x y z hr1 hx hy hz hxz hyz,
    state_conserved r x y z⟩

private lemma state_value (r x y z : ℝ) :
    flowValue (0 : Fin 8) (state r x y z) = 2 + 2 * r - (x + y + z) := by
  norm_num [flowValue, state, Fin.sum_univ_succ]
  ring

private def path (j : Fin 3) (i : ℕ) : Fin 8 :=
  match j.val, i with
  | _, 0 => 0
  | 0, 1 | 1, 1 => 2
  | 0, 2 | 1, 2 => 1
  | 0, 3 | 2, 1 => 4
  | 0, 4 | 2, 2 => 3
  | 0, 5 | 1, 4 | 2, 4 => 5
  | 0, 6 | 1, 3 | 2, 3 => 6
  | 1, 5 => 3
  | 1, 6 => 4
  | 2, 5 => 1
  | 2, 6 => 2
  | _, _ => 7

private lemma path_simple (j : Fin 3) :
    ∀ i k, i ≤ 7 → k ≤ 7 → path j i = path j k → i = k := by
  have hinj : Function.Injective (fun i : Fin 8 => path j i.val) := by
    fin_cases j <;> decide
  intro i k hi hk h
  exact congrArg Fin.val (hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k, by omega⟩) h)

private lemma exists_step (P : ℕ → Prop) :
    (∃ i, i < 7 ∧ P i) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 ∨ P 4 ∨ P 5 ∨ P 6 := by
  constructor
  · rintro ⟨i, hi, h⟩
    interval_cases i <;> tauto
  · intro h
    rcases h with h | h | h | h | h | h | h
    all_goals exact ⟨_, by omega, h⟩

private lemma augment0 (r a b : ℝ) (hr1 : r ≤ 1)
    (hb : 0 < b) (hba : b ≤ a) (hbr : b ≤ r) :
    state r (a - b) 0 b = augmentFlow (path 0) 7 (capacity r) (state r a b 0) b := by
  have hA : (1 + r - a - b) / 2 < 10 := by linarith
  have hB : (1 - a) / 2 < 10 := by linarith
  have hC : (r - b) / 2 < 10 := by linarith
  have hAB : (1 + r - a - b) / 2 + (1 - a) / 2 < 10 := by linarith
  have hRB : r + (1 - a) / 2 < 10 := by linarith
  have h1C : 1 + (r - b) / 2 < 10 := by linarith
  have hR : 0 < r := lt_of_lt_of_le hb hbr
  funext u v
  simp only [augmentFlow, exists_step]
  norm_num [path, state, capacity, hA, hB, hC, hAB, hRB, h1C, hR]
  fin_cases u <;> fin_cases v <;> norm_num <;> linarith

private lemma gaps0 (r a b : ℝ) (hr1 : r ≤ 1)
    (hb : 0 < b) (hba : b ≤ a) (hbr : b ≤ r) :
    ∀ i, i < 7 → b ≤ resGap (capacity r) (state r a b 0) (path 0) i := by
  intro i hi
  interval_cases i <;> norm_num [resGap, path, state, capacity] <;>
    (try split_ifs) <;> linarith

private lemma residual0 (r a b : ℝ) (hr1 : r ≤ 1)
    (hb : 0 < b) (hba : b ≤ a) :
    IsAugmentingPath (capacity r) (state r a b 0) 0 7 7 (path 0) := by
  refine ⟨rfl, rfl, ?_, path_simple 0⟩
  intro i hi
  interval_cases i <;> norm_num [path, state, capacity] <;> first | linarith | left; linarith

private lemma step0 (r a b : ℝ) (hr1 : r ≤ 1)
    (hb : 0 < b) (hba : b ≤ a) (hbr : b ≤ r) :
    IsFFStep (capacity r) 0 7 (state r a b 0) (state r (a - b) 0 b) := by
  refine ⟨7, path 0, b, residual0 r a b hr1 hb hba, hb,
    gaps0 r a b hr1 hb hba hbr, ?_,
    augment0 r a b hr1 hb hba hbr⟩
  refine ⟨3, by norm_num, ?_⟩
  norm_num [resGap, path, state, capacity]

private lemma augment1 (r a b : ℝ) (hr1 : r ≤ 1)
    (hb : 0 < b) (hba : b ≤ a) (hbr : b ≤ r) :
    state r 0 b (a - b) = augmentFlow (path 1) 7 (capacity r) (state r b 0 a) b := by
  have hA : (1 + r - b) / 2 < 10 := by linarith
  have hB : (1 - b - a) / 2 < 10 := by linarith
  have hC : (r - a) / 2 < 10 := by linarith
  have hAB : (1 + r - b) / 2 + (1 - b - a) / 2 < 10 := by linarith
  have hRB : r + (1 - b - a) / 2 < 10 := by linarith
  have h1C : 1 + (r - a) / 2 < 10 := by linarith
  have hR : 0 < r := lt_of_lt_of_le hb hbr
  funext u v
  simp only [augmentFlow, exists_step]
  norm_num [path, state, capacity, hA, hB, hC, hAB, hRB, h1C, hR]
  fin_cases u <;> fin_cases v <;> norm_num <;> linarith

private lemma gaps1 (r a b : ℝ) (hr1 : r ≤ 1)
    (hb : 0 < b) (hba : b ≤ a) (hbr : b ≤ r) :
    ∀ i, i < 7 → b ≤ resGap (capacity r) (state r b 0 a) (path 1) i := by
  intro i hi
  interval_cases i <;> norm_num [resGap, path, state, capacity] <;>
    (try split_ifs) <;> linarith

private lemma residual1 (r a b : ℝ) (hr1 : r ≤ 1)
    (hb : 0 < b) (hba : b ≤ a) (hbr : b ≤ r) :
    IsAugmentingPath (capacity r) (state r b 0 a) 0 7 7 (path 1) := by
  refine ⟨rfl, rfl, ?_, path_simple 1⟩
  intro i hi
  interval_cases i <;> norm_num [path, state, capacity] <;> first | linarith | left; linarith

private lemma step1 (r a b : ℝ) (hr1 : r ≤ 1)
    (hb : 0 < b) (hba : b ≤ a) (hbr : b ≤ r) :
    IsFFStep (capacity r) 0 7 (state r b 0 a) (state r 0 b (a - b)) := by
  refine ⟨7, path 1, b, residual1 r a b hr1 hb hba hbr, hb,
    gaps1 r a b hr1 hb hba hbr, ?_,
    augment1 r a b hr1 hb hba hbr⟩
  refine ⟨1, by norm_num, ?_⟩
  norm_num [resGap, path, state, capacity]

private lemma augment2 (r a b : ℝ) (hr1 : r ≤ 1)
    (hb : 0 < b) (hba : b ≤ a) (hbr : b ≤ r) :
    state r b (a - b) 0 = augmentFlow (path 2) 7 (capacity r) (state r 0 a b) b := by
  have hA : (1 + r - a) / 2 < 10 := by linarith
  have hB : (1 - b) / 2 < 10 := by linarith
  have hC : (r - a - b) / 2 < 10 := by linarith
  have hAB : (1 + r - a) / 2 + (1 - b) / 2 < 10 := by linarith
  have hRB : r + (1 - b) / 2 < 10 := by linarith
  have h1C : 1 + (r - a - b) / 2 < 10 := by linarith
  have hR : 0 < r := lt_of_lt_of_le hb hbr
  funext u v
  simp only [augmentFlow, exists_step]
  norm_num [path, state, capacity, hA, hB, hC, hAB, hRB, h1C, hR]
  fin_cases u <;> fin_cases v <;> norm_num <;> linarith

private lemma gaps2 (r a b : ℝ) (hr1 : r ≤ 1)
    (hb : 0 < b) (hba : b ≤ a) (hbr : b ≤ r) :
    ∀ i, i < 7 → b ≤ resGap (capacity r) (state r 0 a b) (path 2) i := by
  intro i hi
  interval_cases i <;> norm_num [resGap, path, state, capacity] <;>
    (try split_ifs) <;> linarith

private lemma residual2 (r a b : ℝ) (hr1 : r ≤ 1)
    (hb : 0 < b) (hba : b ≤ a) :
    IsAugmentingPath (capacity r) (state r 0 a b) 0 7 7 (path 2) := by
  refine ⟨rfl, rfl, ?_, path_simple 2⟩
  intro i hi
  interval_cases i <;> norm_num [path, state, capacity] <;> linarith

private lemma step2 (r a b : ℝ) (hr1 : r ≤ 1)
    (hb : 0 < b) (hba : b ≤ a) (hbr : b ≤ r) :
    IsFFStep (capacity r) 0 7 (state r 0 a b) (state r b (a - b) 0) := by
  refine ⟨7, path 2, b, residual2 r a b hr1 hb hba, hb,
    gaps2 r a b hr1 hb hba hbr, ?_,
    augment2 r a b hr1 hb hba hbr⟩
  refine ⟨3, by norm_num, ?_⟩
  norm_num [resGap, path, state, capacity]

private noncomputable def tailFlow (r : ℝ) (k : ℕ) : Fin 8 → Fin 8 → ℝ :=
  match k % 3 with
  | 0 => state r (r ^ k) (r * r ^ k) 0
  | 1 => state r (r * r ^ k) 0 (r ^ k)
  | _ => state r 0 (r ^ k) (r * r ^ k)

private lemma tail_feasible (k : ℕ) :
    IsFeasibleFlow (capacity ratio) 0 7 (tailFlow ratio k) := by
  obtain ⟨hr, hr1, he⟩ := ratio_spec
  have hq := pow_nonneg hr.le k
  have hq1 : ratio ^ k ≤ 1 := pow_le_one₀ hr.le hr1.le
  have hmul : (1 + ratio) * ratio = 1 := by nlinarith [he]
  have hmul2 : (1 + ratio) * ratio ^ 2 = ratio := by
    calc
      (1 + ratio) * ratio ^ 2 = ((1 + ratio) * ratio) * ratio := by ring
      _ = ratio := by rw [hmul, one_mul]
  have hmod := Nat.mod_lt k (show 0 < 3 by decide)
  generalize hm : k % 3 = j at hmod
  interval_cases j
  · simp only [tailFlow, hm]
    apply state_feasible _ _ _ _ hr.le hr1.le hq (mul_nonneg hr.le hq) (by norm_num)
    · nlinarith
    · simpa using hq1
    · nlinarith
  · have hq2 : ratio ^ k ≤ ratio := by
      simpa using pow_le_pow_of_le_one hr.le hr1.le (show 1 ≤ k by omega)
    have hb := mul_le_mul_of_nonneg_left hq2 (by linarith : 0 ≤ 1 + ratio)
    simp only [tailFlow, hm]
    apply state_feasible _ _ _ _ hr.le hr1.le (mul_nonneg hr.le hq) (by norm_num) hq
    · nlinarith
    · nlinarith [hmul]
    · simpa using hq2
  · have hq2 : ratio ^ k ≤ ratio ^ 2 :=
      pow_le_pow_of_le_one hr.le hr1.le (show 2 ≤ k by omega)
    have hb := mul_le_mul_of_nonneg_left hq2 (by linarith : 0 ≤ 1 + ratio)
    simp only [tailFlow, hm]
    apply state_feasible _ _ _ _ hr.le hr1.le (by norm_num) hq (mul_nonneg hr.le hq)
    · nlinarith
    · nlinarith
    · nlinarith [hmul2]

private lemma tail_step (k : ℕ) :
    IsFFStep (capacity ratio) 0 7 (tailFlow ratio k) (tailFlow ratio (k + 1)) := by
  obtain ⟨hr, hr1, he⟩ := ratio_spec
  have hq := pow_pos hr k
  have hq1 : ratio ^ k ≤ 1 := pow_le_one₀ hr.le hr1.le
  have hb : 0 < ratio * ratio ^ k := mul_pos hr hq
  have hba : ratio * ratio ^ k ≤ ratio ^ k := by nlinarith
  have hbr : ratio * ratio ^ k ≤ ratio := by nlinarith
  have hdiff : ratio ^ k - ratio ^ k * ratio = ratio * (ratio ^ k * ratio) := by
    nlinarith [congrArg (fun x : ℝ => ratio ^ k * x) he]
  have hmod := Nat.mod_lt k (show 0 < 3 by decide)
  generalize hm : k % 3 = j at hmod
  interval_cases j
  · have hn : (k + 1) % 3 = 1 := by omega
    simpa only [tailFlow, hm, hn, pow_succ, hdiff, mul_comm ratio (ratio ^ k)] using
      step0 ratio (ratio ^ k) (ratio * ratio ^ k) hr1.le hb hba hbr
  · have hn : (k + 1) % 3 = 2 := by omega
    simpa only [tailFlow, hm, hn, pow_succ, hdiff, mul_comm ratio (ratio ^ k)] using
      step1 ratio (ratio ^ k) (ratio * ratio ^ k) hr1.le hb hba hbr
  · have hn : (k + 1) % 3 = 0 := by omega
    simpa only [tailFlow, hm, hn, pow_succ, hdiff, mul_comm ratio (ratio ^ k)] using
      step2 ratio (ratio ^ k) (ratio * ratio ^ k) hr1.le hb hba hbr

private lemma tail_value (k : ℕ) :
    flowValue (0 : Fin 8) (tailFlow ratio k) =
      2 + 2 * ratio - (1 + ratio) * ratio ^ k := by
  have hmod := Nat.mod_lt k (show 0 < 3 by decide)
  generalize hm : k % 3 = j at hmod
  interval_cases j <;> simp only [tailFlow, hm, state_value] <;> ring

private noncomputable def firstFlow (u v : Fin 8) : ℝ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 7) then 1 else 0

private noncomputable def run (k : ℕ) : Fin 8 → Fin 8 → ℝ :=
  match k with
  | 0 => fun _ _ => 0
  | 1 => firstFlow
  | k + 2 => tailFlow ratio k

private def shortPath (j : Fin 2) (i : ℕ) : Fin 8 :=
  match i with
  | 0 => 0
  | 1 => if j = 0 then 1 else 3
  | 2 => if j = 0 then 2 else 4
  | _ => 7

private lemma short_simple (j : Fin 2) :
    ∀ i k, i ≤ 3 → k ≤ 3 → shortPath j i = shortPath j k → i = k := by
  have hinj : Function.Injective (fun i : Fin 4 => shortPath j i.val) := by
    fin_cases j <;> decide
  intro i k hi hk h
  exact congrArg Fin.val (hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k, by omega⟩) h)

private lemma exists_short (P : ℕ → Prop) :
    (∃ i, i < 3 ∧ P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨i, hi, h⟩
    interval_cases i <;> tauto
  · intro h
    rcases h with h | h | h
    all_goals exact ⟨_, by omega, h⟩

private lemma first_feasible : IsFeasibleFlow (capacity ratio) 0 7 firstFlow := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    simp only [firstFlow]
    split_ifs <;> norm_num
  · intro u v
    have hr := ratio_spec.1.le
    fin_cases u <;> fin_cases v <;> norm_num [firstFlow, capacity]; exact hr
  · intro v hs ht
    fin_cases v <;> simp [firstFlow] at *

private lemma initial_step : IsFFStep (capacity ratio) 0 7 (fun _ _ => 0) firstFlow := by
  refine ⟨3, shortPath 0, 1, ⟨rfl, rfl, ?_, short_simple 0⟩, by norm_num, ?_,
    ⟨1, by norm_num, by norm_num [resGap, shortPath, capacity]⟩, ?_⟩
  · intro i hi
    interval_cases i <;> norm_num [shortPath, capacity]
  · intro i hi
    interval_cases i <;> norm_num [resGap, shortPath, capacity]
  · funext u v
    simp only [augmentFlow, exists_short]
    norm_num [shortPath, capacity]
    fin_cases u <;> fin_cases v <;> norm_num [firstFlow]

private lemma second_step : IsFFStep (capacity ratio) 0 7 firstFlow (tailFlow ratio 0) := by
  obtain ⟨hr, hr1, _⟩ := ratio_spec
  have h10 : ratio ≤ 10 := by linarith
  refine ⟨3, shortPath 1, ratio, ⟨rfl, rfl, ?_, short_simple 1⟩, hr, ?_,
    ⟨1, by norm_num, ?_⟩, ?_⟩
  · intro i hi
    interval_cases i <;> norm_num [shortPath, capacity, firstFlow, hr]
  · intro i hi
    interval_cases i <;> norm_num [resGap, shortPath, capacity, firstFlow, hr, h10]
  · norm_num [resGap, shortPath, capacity, firstFlow, hr]
  · funext u v
    simp only [augmentFlow, exists_short]
    norm_num [shortPath, capacity, firstFlow, hr]
    fin_cases u <;> fin_cases v <;> norm_num [tailFlow, state, firstFlow]

private lemma run_feasible (k : ℕ) : IsFeasibleFlow (capacity ratio) 0 7 (run k) := by
  rcases k with _ | k
  · exact ⟨by simp [run], capacity_nonneg ratio ratio_spec.1.le, by simp [run]⟩
  rcases k with _ | k
  · exact first_feasible
  · exact tail_feasible k

private lemma run_step (k : ℕ) : IsFFStep (capacity ratio) 0 7 (run k) (run (k + 1)) := by
  rcases k with _ | k
  · exact initial_step
  rcases k with _ | k
  · exact second_step
  · exact tail_step k

private lemma run_tendsto :
    Filter.Tendsto (fun k => flowValue (0 : Fin 8) (run k))
      Filter.atTop (nhds (2 + 2 * ratio)) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one ratio_spec.1.le ratio_spec.2.1
  have hlim : Filter.Tendsto
      (fun k : ℕ => 2 + 2 * ratio - (1 + ratio) * ratio ^ k)
      Filter.atTop (nhds (2 + 2 * ratio - (1 + ratio) * 0)) :=
    Filter.Tendsto.sub tendsto_const_nhds (hpow.const_mul (1 + ratio))
  have htail : Filter.Tendsto (fun k => flowValue (0 : Fin 8) (run (k + 2)))
      Filter.atTop (nhds (2 + 2 * ratio)) := by
    simpa only [run, tail_value, mul_zero, sub_zero] using hlim
  exact (Filter.tendsto_add_atTop_iff_nat 2).mp htail

private noncomputable def comparison (u v : Fin 8) : ℝ :=
  if u = 0 ∧ v = 7 then 10 else 0

private lemma comparison_feasible :
    IsFeasibleFlow (capacity ratio) 0 7 comparison := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    simp only [comparison]
    split_ifs <;> norm_num
  · intro u v
    have hr := ratio_spec.1.le
    fin_cases u <;> fin_cases v <;> norm_num [comparison, capacity]; exact hr
  · intro v hs ht
    fin_cases v <;> simp [comparison] at *

private lemma comparison_value : flowValue (0 : Fin 8) comparison = 10 := by
  norm_num [comparison, flowValue, Fin.sum_univ_succ]

/-- **Augmenting paths need not reach a maximum flow on irrational capacities.** There is a
finite directed network with nonnegative arc capacities, at least one of them irrational, on
which the Ford–Fulkerson method, for a suitable infinite choice of augmenting paths, never
terminates: the run starts from the zero flow (`f 0 = fun _ _ => 0`), every iterate is a
feasible flow, each iterate augments the previous one along an augmenting path by the
bottleneck amount, and the flow values converge to a limit strictly smaller than the value
of every maximum flow. The requirements that `s ≠ t` and that capacities are nonnegative
are the standard hypotheses of the sources.

Sources: L. R. Ford Jr. and D. R. Fulkerson, *Flows in Networks*, Princeton University
Press, 1962, Ch. I, §5–8, `https://doi.org/10.1515/9781400875184` (10-vertex network);
U. Zwick, "The smallest networks on which the Ford–Fulkerson maximum flow procedure may
fail to terminate", *Theoretical Computer Science* 148(1) (1995), 165–170,
`https://doi.org/10.1016/0304-3975(95)00022-O` (6-vertex, 9-edge networks, one with a
capacity of `(√5 - 1)/2`). -/
public theorem ford_fulkerson_irrational_nonconvergence :
  ∃ (n : ℕ) (cap : Fin n → Fin n → ℝ) (s t : Fin n),
    s ≠ t ∧
    (∀ u v, 0 ≤ cap u v) ∧
    (∃ u v, Irrational (cap u v)) ∧
    ∃ (f : ℕ → Fin n → Fin n → ℝ) (L : ℝ),
      (f 0 = fun _ _ => 0) ∧
      (∀ k, IsFeasibleFlow cap s t (f k)) ∧
      (∀ k, IsFFStep cap s t (f k) (f (k + 1))) ∧
      Filter.Tendsto (fun k => flowValue s (f k)) Filter.atTop (nhds L) ∧
      ∀ fmax : Fin n → Fin n → ℝ, IsFeasibleFlow cap s t fmax →
        (∀ f' : Fin n → Fin n → ℝ, IsFeasibleFlow cap s t f' →
          flowValue s f' ≤ flowValue s fmax) →
        L < flowValue s fmax
     := by
  refine ⟨8, capacity ratio, 0, 7, by decide, capacity_nonneg ratio ratio_spec.1.le,
    ⟨3, 4, ratio_irrational⟩, run, 2 + 2 * ratio, rfl, run_feasible, run_step,
    run_tendsto, ?_⟩
  intro fmax _ hmax
  have h := hmax comparison comparison_feasible
  rw [comparison_value] at h
  have hr1 := ratio_spec.2.1
  linarith

end MathlibExt.GraphTheory.FordFulkersonIrrationalNonconvergenceWanted
