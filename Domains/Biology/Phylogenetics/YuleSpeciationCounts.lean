/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Tree.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # Event counts for uniformly split Yule trees -/

@[expose] public section

namespace WantedExt.Biology.SpeciationCountsWanted

open scoped BigOperators Topology
open Filter

/-- A split history for `n` tips assigns to each forward event `e + 1`, for `e = 0, …, n - 2`
(`n - 1` events), one of the `e + 1` current leaves, as an index `0, …, e` in left-to-right order.
Uniform histories are independent uniform choices at every step of the embedded pure-birth Yule
chain. -/
abbrev SplitHistory (n : ℕ) := (e : Fin (n - 1)) → Fin (e.val + 1)

/-- Replace leaf `i`, in left-to-right order, by a split labeled with its forward event rank.
The tree construction supplies indices smaller than the current number of leaves. -/
def splitLeaf (k i : ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | .nil => .node k .nil .nil
  | .node a l r =>
      if i < l.numLeaves then .node a (splitLeaf k i l) r
      else .node a l (splitLeaf k (i - l.numLeaves) r)

/-- The ranked binary tree built from the split history `h`: start from a single leaf and, for
`e = 0, …, n - 2` in turn, replace the leaf with index `h e` (left to right, from 0) by an internal
node labelled `e + 1` with two leaves. -/
def yuleTree (n : ℕ) (h : SplitHistory n) : BinaryTree ℕ :=
  (List.finRange (n - 1)).foldl (fun t e => splitLeaf (e.val + 1) (h e).val t) .nil

/-- Internal-node event ranks on the lineage to the `i`-th leaf, in forward order.
Its length is the root-to-tip edge depth. -/
def lineage : BinaryTree ℕ → ℕ → List ℕ
  | .nil, _ => []
  | .node a l r, i =>
      a :: (if i < l.numLeaves then lineage l i else lineage r (i - l.numLeaves))

/-- The longest common prefix of the lists `a` and `b`: their entries up to the first position where
they differ or one of them ends. On the lineages of two distinct tips of a tree whose internal
labels are distinct, it lists the event ranks from the root to their most recent common ancestor,
that ancestor included; this definition does not prove that reading. -/
def commonEvents (a b : List ℕ) : List ℕ :=
  ((a.zip b).takeWhile (fun z => z.1 == z.2)).map Prod.fst

/-- Expectation under the conditioned Yule topology law: independent uniform leaf splits
until there are `n ≥ 1` tips. Equal exponential clocks of positive rate select a current lineage
uniformly; their holding times do not enter this embedded law. Outside the positive-rate
parameter domain this definition returns zero, without a probability interpretation. -/
noncomputable def treeExpectation (rate : ℝ) (n : ℕ) (f : BinaryTree ℕ → ℝ) : ℝ :=
  if 0 < rate then 𝔼 h : SplitHistory n, f (yuleTree n h) else 0

/-- The expectation of `f` applied to the lineage of a tip chosen uniformly among the `n` tips
(indices `0, …, n - 1`), independently of the tree, the tree being drawn by
`treeExpectation rate n`. For `n = 0` the average over no tips is zero. All expectations here are
finite averages, so no integrability convention is needed. -/
noncomputable def tipExpectation (rate : ℝ) (n : ℕ) (f : List ℕ → ℝ) : ℝ :=
  treeExpectation rate n (fun t => 𝔼 i : Fin n, f (lineage t i.val))

/-- The expectation of `f a b`, where `a` and `b` are the lineages of an ordered pair of distinct
tips chosen uniformly among the `n (n - 1)` such pairs, independently of the tree, the tree being
drawn by `treeExpectation rate n`. For symmetric observables this agrees with uniform unordered-pair
sampling. For `n ≤ 1` there is no such pair and the average is zero. -/
noncomputable def pairExpectation (rate : ℝ) (n : ℕ) (f : List ℕ → List ℕ → ℝ) : ℝ :=
  treeExpectation rate n (fun t =>
    𝔼 ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 ≠ ij.2),
      f (lineage t ij.1.val) (lineage t ij.2.val))

/-- Mean edge depth of a uniform tip. -/
noncomputable def tipMean (rate : ℝ) (n : ℕ) : ℝ :=
  tipExpectation rate n (fun a => (a.length : ℝ))

/-- Mean number of shared events strictly before the MRCA of a uniform distinct pair. -/
noncomputable def ancestorMean (rate : ℝ) (n : ℕ) : ℝ :=
  pairExpectation rate n (fun a b => ((commonEvents a b).dropLast.length : ℝ))

/-- Variance of the edge depth of a uniform tip. -/
noncomputable def tipVariance (rate : ℝ) (n : ℕ) : ℝ :=
  tipExpectation rate n (fun a => ((a.length : ℝ) - tipMean rate n) ^ 2)

/-- Variance of the shared event count strictly before the MRCA. -/
noncomputable def ancestorVariance (rate : ℝ) (n : ℕ) : ℝ :=
  pairExpectation rate n (fun a b =>
    (((commonEvents a b).dropLast.length : ℝ) - ancestorMean rate n) ^ 2)

/-- The second-order harmonic number `H_{n,2} = Σ_{i=1}^{n} 1/i^2`, as a real number. -/
noncomputable def harmonicSecond (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℝ) ^ 2

/-- The finite product `b_{n,y} = Π_{i=1}^{n} i/(y + i) = (1/(y+1)) (2/(y+2)) ⋯ (n/(y+n))`, with
`b_{0,y} = 1`. Its factors are positive for `y > -1`. -/
noncomputable def bProduct (n : ℕ) (y : ℝ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 n, (i : ℝ) / (y + i)

/-- The expectation of `f m` when the marks `m e`, one for each of the `n - 1` events, are
independent Bernoulli(`p`): the sum over `m` of `(Π_e w (m e)) * f m`, with `w true = p` and
`w false = 1 - p`. The weights form a probability law when `0 ≤ p ≤ 1`. -/
noncomputable def markExpectation (n : ℕ) (p : ℝ)
    (f : (Fin (n - 1) → Bool) → ℝ) : ℝ :=
  ∑ m : Fin (n - 1) → Bool, (∏ e, if m e then p else 1 - p) * f m

/-- Number of marked events on a lineage whose ranks lie in `1, …, n - 1`. -/
def markedCount (n : ℕ) (m : Fin (n - 1) → Bool) (a : List ℕ) : ℕ :=
  a.countP (fun k => if hk : k - 1 < n - 1 then m ⟨k - 1, hk⟩ else false)

/-- The sum, over pairs `i < j < n` of tip indices, of `|a| + |b|` minus twice the length of their
longest common prefix (`commonEvents a b`) with its last entry removed, in ℕ with truncated
subtraction, where `a` and `b` are the lineages of tips `i` and `j` in `t`. On a tree with `n`
leaves whose internal labels are distinct this is the total edge-count distance over unordered pairs
of distinct tips; this definition does not prove that. -/
def totalArea (n : ℕ) (t : BinaryTree ℕ) : ℕ :=
  ∑ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
    let a := lineage t ij.1.val
    let b := lineage t ij.2.val
    a.length + b.length - 2 * (commonEvents a b).dropLast.length

end WantedExt.Biology.SpeciationCountsWanted
end

namespace WantedExt.Biology.SpeciationCountsWanted
open Finset Filter Topology Real
open scoped BigOperators

private abbrev Word := List ℕ
private abbrev Tree := BinaryTree ℕ

private lemma leaf_count (t : Tree) (k r : ℕ) :
    (splitLeaf k r t).numLeaves = t.numLeaves + 1 := by
  induction t generalizing r with
  | nil => rfl
  | node a l r' il ir =>
    simp only [splitLeaf]; split <;> simp [BinaryTree.numLeaves, il, ir] <;> omega

-- The two daughters replace the chosen leaf in its old position and the next position.
private lemma split_line (t : Tree) (k r j : ℕ) (hr : r < t.numLeaves)
    (hj : j < t.numLeaves + 1) :
    lineage (splitLeaf k r t) j =
      lineage t (if j ≤ r then j else j - 1) ++ (if j = r ∨ j = r + 1 then [k] else []) := by
  induction t generalizing r j with
  | nil =>
    change r < 1 at hr
    change j < 2 at hj
    have : r = 0 := by omega
    subst r; interval_cases j <;> rfl
  | node a l u il iu =>
    simp only [BinaryTree.numLeaves] at hr hj
    by_cases h : r < l.numLeaves
    · simp only [splitLeaf, ite_eq_left h, lineage, leaf_count]
      by_cases hjl : j < l.numLeaves + 1
      · rw [ite_eq_left hjl, il r j h hjl]
        split_ifs <;> simp_all <;> omega
      · rw [ite_eq_right hjl]
        have h₁ : ¬j ≤ r := by omega
        have h₂ : ¬(j - 1 < l.numLeaves) := by omega
        have h₃ : ¬(j = r ∨ j = r + 1) := by omega
        simp [h₁, h₂, h₃, show j - (l.numLeaves + 1) = j - 1 - l.numLeaves by omega]
    · simp only [splitLeaf, ite_eq_right h, lineage]
      by_cases hjl : j < l.numLeaves
      · simp [hjl, show j ≤ r by omega, show ¬(j = r ∨ j = r + 1) by omega]
      · rw [ite_eq_right hjl, iu (r - l.numLeaves) (j - l.numLeaves) (by omega) (by omega)]
        have e₁ : (j - l.numLeaves ≤ r - l.numLeaves) ↔ j ≤ r := by omega
        have e₂ : (j - l.numLeaves = r - l.numLeaves ∨ j - l.numLeaves = r - l.numLeaves + 1) ↔
            (j = r ∨ j = r + 1) := by omega
        simp only [e₁, e₂]
        by_cases e : j ≤ r
        · simp [e, hjl]
        · have z : ¬j - 1 < l.numLeaves := by omega
          simp [e, z, show j - l.numLeaves - 1 = j - 1 - l.numLeaves by omega]

private abbrev H (m : ℕ) := (e : Fin m) → Fin (e.val + 1)
private def tree (m : ℕ) (h : H m) := yuleTree (m + 1) h
private lemma tree_snoc (m : ℕ) (h : H m) (r : Fin (m + 1)) :
    tree (m + 1) (Fin.snoc h r) = splitLeaf (m + 1) r (tree m h) := by
  change (List.finRange (m + 1)).foldl _ .nil = splitLeaf _ _ ((List.finRange m).foldl _ .nil)
  simp only [List.finRange_succ_last (n := m),
    List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.val_last, Fin.val_castSucc]
  rfl

private lemma tree_info (m : ℕ) (h : H m) : (tree m h).numLeaves = m + 1 ∧
    ∀ i : Fin (m + 1), ∀ k ∈ lineage (tree m h) i, 1 ≤ k ∧ k ≤ m := by
  induction m with
  | zero => simp [tree, yuleTree, lineage, BinaryTree.numLeaves]
  | succ m ih =>
    obtain ⟨⟨r, h⟩, rfl⟩ := (Fin.snocEquiv (fun e : Fin (m + 1) => Fin (e.val + 1))).surjective h
    change (tree (m + 1) (Fin.snoc h r)).numLeaves = _ ∧ _
    obtain ⟨hl, hw⟩ := ih h
    simp only [Fin.snocEquiv_apply, tree_snoc, leaf_count, hl, true_and]
    intro i k hk
    rw [split_line _ _ _ _ (by simpa [hl] using r.isLt) (by simpa [hl] using i.isLt)] at hk
    have hj : (if i.val ≤ r.val then i.val else i.val - 1) < m + 1 := by split <;> omega
    rcases List.mem_append.mp hk with hk | hk
    · obtain ⟨h₁, h₂⟩ := hw ⟨_, hj⟩ k hk; exact ⟨h₁, by omega⟩
    · split at hk <;> simp_all

private lemma common_cons (x y : ℕ) (a b : Word) : commonEvents (x :: a) (y :: b) =
    if x = y then x :: commonEvents a b else [] := by by_cases e : x = y <;> simp [commonEvents, e]

private lemma common_comm (a b : Word) : commonEvents a b = commonEvents b a := by
  induction a generalizing b with
  | nil => simp [commonEvents]
  | cons x a ih => cases b with
    | nil => simp [commonEvents]
    | cons y b =>
      by_cases e : x = y
      · subst y; simp [common_cons, ih b]
      · simp [common_cons, e, Ne.symm e]

private lemma common_self (a : Word) : commonEvents a a = a := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [common_cons, ih]

private lemma common_extend (a b : Word) {k : ℕ} (hk : k ∉ b) :
    commonEvents (a ++ [k]) b = commonEvents a b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [commonEvents]
  | cons x a ih => cases b with
    | nil => simp [commonEvents]
    | cons y b => simp only [List.cons_append, common_cons]; split <;> simp_all

private abbrev lines {m : ℕ} (h : H m) (i : Fin (m + 1)) := lineage (tree m h) i
private lemma line_old {m : ℕ} (h : H m) (r i : Fin (m + 1)) :
    lines (Fin.snoc h r : H (m + 1)) (r.succ.succAbove i) =
    lines h i ++ (if i = r then [m + 1] else []) := by
  unfold lines; rw [tree_snoc, split_line]
  · by_cases hi : i ≤ r
    · rw [Fin.succAbove_of_castSucc_lt _ _ (show i.val < r.val + 1 by omega)]
      simp only [Fin.val_castSucc]
      split_ifs <;> simp_all
      omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (show r.val + 1 ≤ i.val by omega)]
      simp [Fin.val_succ, show ¬i.val + 1 ≤ r.val by omega,
        show i ≠ r by omega]
      omega
  · rw [(tree_info m h).1]; exact r.isLt
  · rw [(tree_info m h).1]; exact Fin.isLt _

private lemma line_dup {m : ℕ} (h : H m) (r : Fin (m + 1)) :
    lines (Fin.snoc h r : H (m + 1)) r.succ = lines h r ++ [m + 1] := by
  unfold lines; rw [tree_snoc, split_line]
  · simp
  · rw [(tree_info m h).1]; exact r.isLt
  · rw [(tree_info m h).1]; exact r.succ.isLt

private noncomputable def tipS {n : ℕ} (v : Fin n → Word) (f : Word → ℝ) := ∑ i, f (v i)
private noncomputable def cell {n : ℕ} (v : Fin n → Word) (f : Word → ℝ) (i j : Fin n) :=
  if i = j then 0 else f (commonEvents (v i) (v j))
private noncomputable def pairS {n : ℕ} (v : Fin n → Word) (f : Word → ℝ) := ∑ i, ∑ j, cell v f i j

private lemma extend_ne {m : ℕ} (h : H m) (i : Fin (m + 1)) : m + 1 ∉ lines h i :=
  fun hk => by have := (tree_info m h).2 i _ hk; omega

private lemma cell_symm {n : ℕ} (v : Fin n → Word) (f : Word → ℝ) (i j : Fin n) :
    cell v f i j = cell v f j i := by
  by_cases h : i = j <;> simp [cell, h, Ne.symm, common_comm (v i) (v j)]

private lemma tip_split {m : ℕ} (h : H m) (r : Fin (m + 1)) (f : Word → ℝ) :
    tipS (lines (Fin.snoc h r : H (m + 1))) f = tipS (lines h) f +
      2 * f (lines h r ++ [m + 1]) - f (lines h r) := by
  unfold tipS; rw [Fin.sum_univ_succAbove _ r.succ]; simp_rw [line_dup, line_old]
  have eq (i : Fin (m + 1)) : f (lines h i ++ (if i = r then [m + 1] else [])) =
      f (lines h i) + (if i = r then f (lines h r ++ [m + 1]) - f (lines h r) else 0) := by
    by_cases e : i = r <;> simp [e]
  simp_rw [eq]; rw [sum_add_distrib]; simp; ring

private lemma pair_split {m : ℕ} (h : H m) (r : Fin (m + 1)) (f : Word → ℝ) :
    pairS (lines (Fin.snoc h r : H (m + 1))) f = pairS (lines h) f +
      2 * (∑ j, cell (lines h) f r j) + 2 * f (lines h r ++ [m + 1]) := by
  let v := lines (Fin.snoc h r : H (m + 1))
  let d := r.succ
  let ins := d.succAbove
  have core (i j : Fin (m + 1)) : cell v f (ins i) (ins j) = cell (lines h) f i j := by
    by_cases eq : i = j
    · subst j; simp [cell]
    have ne : ins i ≠ ins j := Fin.succAbove_right_injective.ne eq
    rw [cell, ite_eq_right ne, cell, ite_eq_right eq]
    dsimp only [v, ins, d]; simp_rw [line_old]
    by_cases ei : i = r
    · subst i; simp [Ne.symm eq, common_extend _ _ (extend_ne h j)]
    · by_cases ej : j = r
      · subst j; simp [ei, common_comm (lines h i) (lines h r ++ [m + 1]),
          common_extend _ _ (extend_ne h i), common_comm (lines h r) (lines h i)]
      · simp [ei, ej]
  have dup (j : Fin (m + 1)) : cell v f d (ins j) = cell (lines h) f r j +
      if j = r then f (lines h r ++ [m + 1]) else 0 := by
    dsimp only [v, ins, d]; rw [cell, ite_eq_right (Fin.succAbove_ne _ _).symm, line_old, line_dup]
    by_cases ej : j = r
    · subst j; simp [cell, common_self]
    · simp [cell, ej, Ne.symm ej, common_extend _ _ (extend_ne h j)]
  have row : (∑ j, cell v f d j) = (∑ j, cell (lines h) f r j) + f (lines h r ++ [m + 1]) := by
    rw [Fin.sum_univ_succAbove _ d]; change cell v f d d + (∑ j, cell v f d (ins j)) = _
    simp only [dup, sum_add_distrib]; simp [cell]
  have other (i : Fin (m + 1)) : (∑ j, cell v f (ins i) j) = cell v f d (ins i) +
      ∑ j, cell (lines h) f i j := by
    rw [Fin.sum_univ_succAbove _ d, cell_symm v f (ins i) d]; simp only [← core]; rfl
  change (∑ i, ∑ j, cell v f i j) = _; rw [Fin.sum_univ_succAbove _ d, row]
  change _ + (∑ i, ∑ j, cell v f (ins i) j) = _
  simp_rw [other, dup]; simp [sum_add_distrib, pairS]; ring

private noncomputable abbrev av {ι : Type*} [Fintype ι] (f : ι → ℝ) := 𝔼 i, f i
private noncomputable def T (n : ℕ) (f : Word → ℝ) := av fun h : SplitHistory n =>
  tipS (fun i : Fin n => lineage (yuleTree n h) i) f
private noncomputable def P (n : ℕ) (f : Word → ℝ) := av fun h : SplitHistory n =>
  pairS (fun i : Fin n => lineage (yuleTree n h) i) f

private lemma av_snoc (m : ℕ) (f : H (m + 1) → ℝ) : av f = av (fun h : H m =>
    av fun r : Fin (m + 1) => f (Fin.snoc h r)) := by
  let e : (Fin (m + 1) × H m) ≃ H (m + 1) := Fin.snocEquiv (fun i : Fin (m + 1) => Fin (i.val + 1))
  rw [show av f = av (fun p => f (e p)) by
    simp only [av, expect_eq_sum_div_card, card_univ, e.sum_comp, Fintype.card_congr e]]
  unfold av
  have split : (𝔼 i, f (e i)) = 𝔼 j : Fin (m + 1), 𝔼 h : H m, f (Fin.snoc h j) := by
    simpa only [univ_product_univ, e, Fin.snocEquiv_apply] using
      Finset.expect_product (univ : Finset (Fin (m + 1))) (univ : Finset (H m)) (fun p => f (e p))
  exact split.trans (expect_comm _ _ _)

private lemma av_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    av f = (∑ i, f i) / (Fintype.card ι : ℝ) :=
  expect_eq_sum_div_card ..

-- Keep the sums over leaves and ordered distinct pairs unnormalized. Averaging
-- over the last split multiplies the following recurrences by the old leaf count.
private lemma T_step {n : ℕ} (hn : 1 ≤ n) (f : Word → ℝ) :
    (n : ℝ) * T (n + 1) f = ((n : ℝ) - 1) * T n f + 2 * T n (fun a => f (a ++ [n])) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change (_ : ℝ) * av (fun h : H (m + 1) => tipS (lines h) f) = _
  rw [av_snoc]; unfold T
  change (m.succ : ℝ) * (𝔼 h : H m, av fun r => tipS (lines (Fin.snoc h r : H (m + 1))) f) =
    (_ - 1) * (𝔼 h : H m, tipS (lines h) f) +
      2 * (𝔼 h : H m, tipS (lines h) (fun a => f (a ++ [m + 1])))
  rw [mul_expect, mul_expect, mul_expect, ← expect_add_distrib]
  apply expect_congr rfl; intro h _
  rw [av_sum]; simp_rw [tip_split]
  simp only [ sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin, ← mul_sum, tipS]
  push_cast; field_simp; ring

private lemma P_step {n : ℕ} (hn : 1 ≤ n) (f : Word → ℝ) :
    (n : ℝ) * P (n + 1) f = ((n : ℝ) + 2) * P n f + 2 * T n (fun a => f (a ++ [n])) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change (_ : ℝ) * av (fun h : H (m + 1) => pairS (lines h) f) = _
  rw [av_snoc]; unfold P T
  change (m.succ : ℝ) * (𝔼 h : H m, av fun r => pairS (lines (Fin.snoc h r : H (m + 1))) f) =
    (_ + 2) * (𝔼 h : H m, pairS (lines h) f) +
      2 * (𝔼 h : H m, tipS (lines h) (fun a => f (a ++ [m + 1])))
  rw [mul_expect, mul_expect, mul_expect, ← expect_add_distrib]
  apply expect_congr rfl; intro h _
  rw [av_sum]; simp_rw [pair_split]
  simp only [ sum_add_distrib, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin, ← mul_sum, tipS, pairS]
  push_cast; field_simp

private lemma pairs_card (n : ℕ) :
    ((univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 ≠ ij.2)).card = n * (n - 1) := by
  have e : (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 ≠ ij.2) =
      (univ : Finset (Fin n)).offDiag := by ext; simp
  rw [e, offDiag_card]; simp [Nat.mul_sub]

private lemma tip_bridge {rate : ℝ} (hr : 0 < rate) (n : ℕ) (f : Word → ℝ) :
    tipExpectation rate n f = T n f / n := by
  simp only [tipExpectation, treeExpectation, ite_eq_left hr, T, av, tipS, expect_eq_sum_div_card,
    card_univ, Fintype.card_fin, ← sum_div]; ring

private lemma pair_bridge {rate : ℝ} (hr : 0 < rate) {n : ℕ} (hn : 1 ≤ n) (f : Word → ℝ) :
    pairExpectation rate n (fun a b => f (commonEvents a b)) = P n f / (n * (n - 1)) := by
  simp only [pairExpectation, treeExpectation, ite_eq_left hr, P, av, pairS, cell,
    expect_eq_sum_div_card,
    pairs_card, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one, sum_filter, Fintype.sum_prod_type,
    ite_not, ← sum_div]; ring

private lemma T_const (n : ℕ) (c : ℝ) : T n (fun _ => c) = n * c := by
  simp [T, av, tipS, expect_const, univ_nonempty]

private lemma P_const {n : ℕ} (c : ℝ) : P n (fun _ => c) = n * (n - 1) * c := by
  have row (v : Fin n → Word) (i : Fin n) : (∑ j, cell v (fun _ => c) i j) = (n - 1) * c := by
    have E (j : Fin n) : cell v (fun _ => c) i j = c - (if i = j then c else 0) := by
      by_cases h : i = j <;> simp [cell, h]
    simp_rw [E]; rw [sum_sub_distrib]; simp; ring
  simp [P, pairS, row, av, expect_const, univ_nonempty]; ring

private lemma T_lin (n : ℕ) (a b : ℝ) (f g : Word → ℝ) :
    T n (fun x => a * f x + b * g x) = a * T n f + b * T n g := by
  simp only [T, av, tipS, sum_add_distrib,← mul_sum, expect_add_distrib,← mul_expect]

private lemma P_lin (n : ℕ) (a b : ℝ) (f g : Word → ℝ) :
    P n (fun x => a * f x + b * g x) = a * P n f + b * P n g := by
  have lin (v : Fin n → Word) (i j : Fin n) :
      cell v (fun x => a * f x + b * g x) i j = a * cell v f i j + b * cell v g i j := by
    by_cases h : i = j <;> simp [cell, h]
  simp only [P, av, pairS, lin, sum_add_distrib,← mul_sum, expect_add_distrib,← mul_expect]

private lemma T_smul (n : ℕ) (a : ℝ) (f : Word → ℝ) : T n (fun x => a * f x) = a * T n f := by
  simpa using T_lin n a 0 f f

private lemma T_one (f : Word → ℝ) : T 1 f = f [] := by
  simp [T, av, tipS, yuleTree, lineage]
private lemma P_one (f : Word → ℝ) : P 1 f = 0 := by simp [P, av, pairS, cell]

private noncomputable abbrev depth (a : Word) : ℝ := a.length
private noncomputable abbrev anc (a : Word) : ℝ := a.dropLast.length
private abbrev h₁ (n : ℕ) : ℝ := (harmonic n : ℝ) - 1
private noncomputable abbrev h₂ (n : ℕ) := harmonicSecond n - 1

private lemma Hnext (n : ℕ) : h₁ (n + 1) = h₁ n + 1 / (n + 1) := by
  unfold h₁; rw [harmonic_succ]; push_cast; ring
private lemma Jnext (n : ℕ) : h₂ (n + 1) = h₂ n + 1 / (n + 1) ^ 2 := by
  unfold h₂ harmonicSecond; rw [sum_Icc_succ_top (by omega)]; push_cast; ring

-- Track the first two raw moments together. The pair recurrences are driven by
-- the tip moments, because sisters share the full lineage of their parent.
private lemma stats {n : ℕ} (hn : 1 ≤ n) :
    T n depth = n * (2 * h₁ n) ∧
    T n (fun a => depth a ^ 2) = n * (4 * (h₁ n) ^ 2 + 2 * h₁ n - 4 * h₂ n) ∧
    P n anc = n * (2 * (n - 1) - 4 * h₁ n) ∧
    P n (fun a => anc a ^ 2) = n * (10 * (n - 1) - 20 * h₁ n - 8 * (h₁ n) ^ 2 + 8 * h₂ n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [T_one, P_one, depth, h₁, h₂, harmonic_succ, harmonicSecond]
  | succ n hn ih =>
    obtain ⟨t, t₂, p, p₂⟩ := ih
    have td := T_step hn depth
    have tdd := T_step hn (fun a => depth a ^ 2)
    have pd := P_step hn anc
    have pdd := P_step hn (fun a => anc a ^ 2)
    have d (a : Word) : depth (a ++ [n]) = 1 * depth a + 1 * 1 := by simp [depth]
    have dd (a : Word) : depth (a ++ [n]) ^ 2 = 1 * (depth a ^ 2) + 1 * (2 * depth a + 1 * 1) := by
      rw [d]
      ring
    simp_rw [dd] at tdd; simp only [T_lin, T_const, t, t₂] at tdd
    simp_rw [d] at td; simp only [T_lin, T_const, t] at td
    simp only [anc, List.dropLast_concat] at pd pdd
    change (n : ℝ) * P (n + 1) anc = ((n : ℝ) + 2) * P n anc + 2 * T n depth at pd
    change (n : ℝ) * P (n + 1) (fun a => anc a ^ 2)=
      ((n : ℝ) + 2) * P n (fun a => anc a ^ 2) + 2 * T n (fun a => depth a ^ 2) at pdd
    rw [p, t] at pd; rw [p₂, t₂] at pdd
    rw [Hnext, Jnext]; push_cast
    have nz : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply (mul_left_cancel₀ nz)
    all_goals first | rw [td] | rw [tdd] | rw [pd] | rw [pdd]
    all_goals (field_simp; ring)

private lemma Bnext (n : ℕ) (y : ℝ) :
    bProduct (n + 1) y = bProduct n y * ((n + 1) / (y + (n + 1))) := by
  unfold bProduct; rw [prod_Icc_succ_top (by omega)]; push_cast; rfl
private lemma Bpos {y : ℝ} (hy : -1 < y) (n : ℕ) : 0 < bProduct n y := by
  apply prod_pos; intro i hi
  have h := (mem_Icc.mp hi).1
  have hi' : 1 ≤ (i : ℝ) := by exact_mod_cast h
  exact div_pos (by linarith) (by linarith)

private lemma Bgamma {y : ℝ} (hy : -1 < y) (n : ℕ) :
    bProduct n y = Gamma ((n : ℝ) + 1) * Gamma (y + 1) / Gamma ((n : ℝ) + y + 1) := by
  induction n with
  | zero => simp [bProduct, (Gamma_pos_of_pos (by linarith : 0 < y + 1)).ne']
  | succ n ih =>
    rw [Bnext, ih]; push_cast
    rw [Gamma_add_one (by positivity : (n : ℝ) + 1 ≠ 0),
      show (n : ℝ) + 1 + y + 1 = ((n : ℝ) + y + 1) + 1 by ring,
      Gamma_add_one (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (n : ℝ) + y + 1 ≠ 0)]
    have e : y + ((n : ℝ) + 1) = (n : ℝ) + y + 1 := by ring
    rw [e]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

private noncomputable abbrev tipGF (n : ℕ) (s : ℝ) := T n (fun a => s ^ a.length)
private noncomputable abbrev sharedGF (n : ℕ) (s : ℝ) := P n (fun a => s ^ a.dropLast.length)

private lemma tipGF_step {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    (n : ℝ) * tipGF (n + 1) s = (n - 1 + 2 * s) * tipGF n s := by
  have h := T_step hn (fun a => s ^ a.length)
  have ext (a : Word) : s ^ (a ++ [n]).length = s * s ^ a.length := by simp [pow_succ, mul_comm]
  simp_rw [ext] at h; rw [T_smul] at h; change _ * T _ _ = _; linear_combination h

private lemma tipGF_eq {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    tipGF n s = 1 / bProduct (n - 1) (2 * s - 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp [tipGF, T_one, bProduct]
  | succ n hn ih =>
    have h := tipGF_step hn s; rw [ih] at h
    have nz : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have nz' := (Bpos (by linarith : -1 < 2 * s - 1) (n - 1)).ne'
    have B := Bnext (n - 1) (2 * s - 1)
    rw [Nat.sub_add_cancel hn] at B
    push_cast [Nat.cast_sub hn] at B
    rw [Nat.add_sub_cancel, B]; apply mul_left_cancel₀ nz; rw [h]
    have e : 2 * s - 1 + ((n : ℝ) - 1 + 1) ≠ 0 := by
      linarith [show 1 ≤ (n : ℝ) by exact_mod_cast hn]
    field_simp [nz, nz', e]
    ring


private lemma pairGF_step {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    (n : ℝ) * sharedGF (n + 1) s = (n + 2) * sharedGF n s + 2 * tipGF n s := by
  simpa only [tipGF, sharedGF, List.dropLast_concat] using
    P_step hn (fun a => s ^ a.dropLast.length)

private lemma pairGF_eq {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    (3 - 2 * s) * sharedGF n s = n * (n + 1) - 2 * tipGF n s := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [sharedGF, tipGF, T_one, P_one]
  | succ n hn ih =>
    have h := pairGF_step hn s
    have t := tipGF_step hn s
    have nz : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    push_cast; apply mul_left_cancel₀ nz
    linear_combination (3 - 2 * s) * h + 2 * t + ((n : ℝ) + 2) * ih

private lemma tip_three {n : ℕ} (hn : 1 ≤ n) : tipGF n (3 / 2) = n * (n + 1) / 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [tipGF, T_one]
  | succ n hn ih =>
    have h := tipGF_step hn (3 / 2); rw [ih] at h
    have nz : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    push_cast; apply mul_left_cancel₀ nz; linear_combination h

-- At the removable point solve the recurrence itself, without cancellation by zero.
private lemma shared_three {n : ℕ} (hn : 1 ≤ n) :
    sharedGF n (3 / 2) = n * (n + 1) * ((harmonic (n + 1) : ℝ) - 3 / 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [sharedGF, P_one, harmonic_succ]
  | succ n hn ih =>
    have h := pairGF_step hn (3 / 2); rw [ih, tip_three hn] at h
    rw [harmonic_succ (n + 1)]; push_cast
    have nz : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    apply mul_left_cancel₀ nz; rw [h]; field_simp; ring

private lemma rank_mass {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    P n (fun a => if a.getLastD 0 = k then 1 else 0) =
      if k < n then 2 * (n : ℝ) * (n + 1) / (((k : ℝ) + 1) * (k + 2)) else 0 := by
  induction n, hn using Nat.le_induction with
  | base => simp [P_one, show ¬k < 1 by omega]
  | succ n hn ih =>
    have h := P_step hn (fun a => if a.getLastD 0 = k then 1 else 0)
    simp only [List.getLastD_concat] at h; rw [T_const, ih] at h
    have nz : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    apply mul_left_cancel₀ nz; rw [h]; push_cast
    rcases lt_trichotomy k n with lt | rfl | gt
    · simp [lt, lt.trans (Nat.lt_succ_self _), lt.ne']; ring
    · simp; field_simp; ring
    · simp [show ¬k < n by omega, show ¬k < n + 1 by omega, gt.ne]

private lemma continuous_shared (n : ℕ) : Continuous (sharedGF n) := by
  unfold sharedGF P av pairS cell
  simp only [expect_eq_sum_div_card]
  apply Continuous.div_const
  apply continuous_finsetSum; intro h _
  apply continuous_finsetSum; intro i _
  apply continuous_finsetSum; intro j _
  split <;> fun_prop

private lemma common_left (a b : Word) : (commonEvents a b).Sublist a := by
  induction a generalizing b with
  | nil => simp [commonEvents]
  | cons x a ih => cases b with
    | nil => simp [commonEvents]
    | cons y b => rw [common_cons]; split <;> simp_all

private lemma area_tree (n : ℕ) (t : Tree) :
    (totalArea n t : ℝ) = ((n : ℝ) - 1) * tipS (fun i : Fin n => lineage t i) depth -
      pairS (fun i : Fin n => lineage t i) anc := by
  let v (i : Fin n) := lineage t i
  let D (i j : Fin n) := depth (v i) + depth (v j) - 2 * anc (commonEvents (v i) (v j))
  have symm (i j) : D i j = D j i := by dsimp only [D]; rw [common_comm, add_comm]
  have safe (i j : Fin n) :
      2 * (commonEvents (v i) (v j)).dropLast.length ≤ (v i).length + (v j).length := by
    have q := (List.dropLast_sublist _).trans (common_left (v i) (v j)) |>.length_le
    have q' := (List.dropLast_sublist _).trans (common_left (v j) (v i)) |>.length_le
    rw [common_comm (v j) (v i)] at q'; omega
  have ar : (totalArea n t : ℝ) = ∑ i, ∑ j, if i < j then D i j else 0 := by
    unfold totalArea; push_cast; rw [sum_filter, Fintype.sum_prod_type]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    dsimp only; split <;> rename_i e
    · rw [Nat.cast_sub (safe i j), Nat.cast_add, Nat.cast_mul]; rfl
    · rfl
  have row (i j : Fin n) : (if i < j then D i j else 0) + (if j < i then D j i else 0) =
      ((depth (v i) - if j = i then depth (v i) else 0) +
       (depth (v j) - if i = j then depth (v j) else 0)) - 2 * cell v anc i j := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt, h.ne, h.ne.symm, D, cell]
    · simp [cell]
    · rw [symm j i]; simp [h, h.not_gt, h.ne, h.ne.symm, D, cell]
  have double : (totalArea n t : ℝ) + (totalArea n t : ℝ) = ∑ i, ∑ j,
      (((depth (v i) - if j = i then depth (v i) else 0) +
       (depth (v j) - if i = j then depth (v j) else 0)) - 2 * cell v anc i j) := by
    rw [ar]; conv_lhs => rhs; rw [sum_comm]
    simp only [←sum_add_distrib]; simp_rw [row]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    sum_ite_eq', mem_univ, ite_true,←mul_sum] at double
  simp only [sum_ite_eq, mem_univ, ite_true] at double
  change _ = (_ - 1) * (∑ i, depth (v i)) - ∑ i, ∑ j, cell v anc i j
  linarith only [double]

private lemma marked_word {n : ℕ} (p : ℝ) (a : Word)
    (valid : ∀ k ∈ a, 1 ≤ k ∧ k < n) :
    markExpectation n p (fun m => (markedCount n m a : ℝ)) = p * depth a := by
  classical
  let w (b : Bool) := if b then p else 1 - p
  have mark (i : Fin (n - 1)) :
      (∑ m : Fin (n - 1) → Bool, (∏ e, w (m e)) * (if m i then (1 : ℝ) else 0)) = p := by
    let u (e : Fin (n - 1)) (b : Bool) := w b * (if e = i then (if b then (1 : ℝ) else 0) else 1)
    have eq (m : Fin (n - 1) → Bool) : (∏ e, u e (m e)) =
        (∏ e, w (m e)) * (if m i then (1 : ℝ) else 0) := by
      simp only [u, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
    simp_rw [← eq]; rw [← Fintype.prod_sum]
    have one (e : Fin (n - 1)) : ∑ b : Bool, u e b = if e = i then p else 1 := by
      by_cases h : e = i <;> simp [u, w, h]
    simp_rw [one]; simp
  induction a with
  | nil => simp [markExpectation, markedCount, depth]
  | cons k a ih =>
    have hk := valid k (by simp)
    have hki : k - 1 < n - 1 := by omega
    have eq (m : Fin (n - 1) → Bool) : (markedCount n m (k :: a) : ℝ) =
        (if m ⟨_, hki⟩ then 1 else 0) + (markedCount n m a : ℝ) := by
      by_cases e : m ⟨_, hki⟩ = true <;> simp [markedCount, hki, e]
      ring
    have ih' := ih (fun k hk => valid k (by simp [hk]))
    dsimp only [markExpectation] at ih' ⊢
    simp_rw [eq, mul_add, sum_add_distrib]
    rw [ih', mark ⟨_, hki⟩]
    simp [depth]; ring

private lemma mark_av {ι : Type*} {S : Finset ι} {n : ℕ} {p : ℝ}
    (f : (Fin (n - 1) → Bool) → ι → ℝ) :
    markExpectation n p (fun m => S.expect (f m)) =
      S.expect (fun i => markExpectation n p (fun m => f m i)) := by
  simp only [markExpectation, mul_expect, expect_sum_comm]

private lemma mark_both {rate : ℝ} (hr : 0 < rate) {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    markExpectation n p (fun m => tipExpectation rate n (fun a => (markedCount n m a : ℝ))) =
      p * tipMean rate n ∧
    markExpectation n p (fun m => pairExpectation rate n (fun a b =>
      (markedCount n m (commonEvents a b).dropLast : ℝ))) = p * ancestorMean rate n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have valid (h : SplitHistory (m + 1)) (i : Fin (m + 1)) (k : ℕ) (hk : k ∈ lines h i) :
      1 ≤ k ∧ k < m + 1 := by have := (tree_info m h).2 i k hk; omega
  constructor
  · simp only [tipMean, tipExpectation, treeExpectation, ite_eq_left hr, mark_av, mul_expect]
    apply expect_congr rfl; intro h _; apply expect_congr rfl; intro i _
    exact marked_word p _ (valid h i)
  · simp only [ancestorMean, pairExpectation, treeExpectation, ite_eq_left hr, mark_av, mul_expect]
    apply expect_congr rfl; intro h _; apply expect_congr rfl; intro ij _
    apply marked_word; intro k hk
    exact valid h ij.1 k (((List.dropLast_sublist _).trans (common_left _ _)).subset hk)

private lemma finite_tip {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) :
    tipMean r n = 2 * (harmonic n : ℝ) - 2 ∧
    tipVariance r n = 2 * ((harmonic n : ℝ) - 1 - 2 * (harmonicSecond n - 1)) ∧
    treeExpectation r n (fun t => (totalArea n t : ℝ)) =
      2 * n * (n + 1) * (harmonic n : ℝ) - 4 * (n : ℝ) ^ 2 := by
  obtain ⟨t, t₂, p, _⟩ := stats hn
  have nz : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have mean : tipMean r n = 2 * h₁ n := by
    unfold tipMean; rw [tip_bridge hr]; change T n depth / n = _; rw [t]; field_simp
  constructor
  · rw [mean]; dsimp [h₁]; ring
  constructor
  · rw [tipVariance, tip_bridge hr]
    let c := tipMean r n
    have e (a : Word) : ((a.length : ℝ) - c) ^ 2 =
        1 * (depth a) ^ 2 + 1 * ((-2 * c) * depth a + 1 * c ^ 2) := by dsimp [depth]; ring
    change T n (fun a => ((a.length : ℝ) - c) ^ 2) / n = _
    simp_rw [e]; rw [T_lin, T_lin, T_const, t, t₂]; dsimp only [c]; rw [mean]
    change _ = 2 * (h₁ n - 2 * h₂ n); field_simp; ring
  · simp only [treeExpectation, ite_eq_left hr, area_tree, expect_sub_distrib, ← mul_expect]
    change ((n : ℝ) - 1) * T n depth - P n anc = _
    rw [t, p]; dsimp [h₁]; ring

private lemma finite_pair {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    ancestorMean r n = 4 * ((n : ℝ) - (harmonic n : ℝ)) / ((n : ℝ) - 1) - 2 ∧
    ancestorVariance r n = 6 - 8 * ((n : ℝ) + 1) * h₁ n ^ 2 / ((n : ℝ) - 1) ^ 2 -
      4 * h₁ n / ((n : ℝ) - 1) + 8 * h₂ n / ((n : ℝ) - 1) := by
  have hn₁ : 1 ≤ n := by omega
  obtain ⟨_, _, p, p₂⟩ := stats hn₁
  have n₂ : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have nz : (n : ℝ) ≠ 0 := by linarith
  have dz : (n : ℝ) - 1 ≠ 0 := by linarith
  have mean : ancestorMean r n = 2 - 4 * h₁ n / ((n : ℝ) - 1) := by
    unfold ancestorMean; rw [pair_bridge hr hn₁ anc]; rw [p]; field_simp
  constructor
  · rw [mean]; dsimp [h₁]; field_simp; ring
  · unfold ancestorVariance
    rw [pair_bridge hr hn₁ (fun a => (anc a - ancestorMean r n) ^ 2)]
    let c := ancestorMean r n
    have e (a : Word) : (anc a - c) ^ 2 =
        1 * anc a ^ 2 + 1 * ((-2 * c) * anc a + 1 * c ^ 2) := by ring
    change P n (fun a => (anc a - c) ^ 2) / _ = _
    simp_rw [e]; rw [P_lin, P_lin, P_const, p, p₂]; dsimp only [c]; rw [mean]; field_simp; ring

private noncomputable def pgfForm (n : ℕ) (s : ℝ) : ℝ :=
  (((n : ℝ) + 1) - 2 / ((n : ℝ) * bProduct (n - 1) (2 * s - 1))) / (((n : ℝ) - 1) * (3 - 2 * s))

private lemma pgf_pair {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs : 0 < s) (he : s ≠ 3 / 2) :
    pairExpectation r n (fun a b => s ^ (commonEvents a b).dropLast.length) = pgfForm n s := by
  have h₁ : 1 ≤ n := by omega
  have h₂ : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have nz : (n : ℝ) ≠ 0 := by linarith
  have dz : (n : ℝ) - 1 ≠ 0 := by linarith
  have ds : 3 - 2 * s ≠ 0 := by intro z; exact he (by linarith)
  have bs := (Bpos (by linarith : -1 < 2 * s - 1) (n - 1)).ne'
  rw [pair_bridge hr h₁ (fun a => s ^ a.dropLast.length)]
  change sharedGF n s / _ = _
  have E := pairGF_eq h₁ s; rw [tipGF_eq h₁ hs] at E
  unfold pgfForm; field_simp at E ⊢; linear_combination E

private lemma pgf_special {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    pairExpectation r n (fun a b => (3 / 2 : ℝ) ^ (commonEvents a b).dropLast.length) =
      ((n : ℝ) + 1) / ((n : ℝ) - 1) * ((harmonic (n + 1) : ℝ) - 3 / 2) := by
  have h₁ : 1 ≤ n := by omega
  have h₂ : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have nz : (n : ℝ) ≠ 0 := by linarith
  have dz : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [pair_bridge hr h₁ (fun a => (3 / 2 : ℝ) ^ a.dropLast.length)]
  change sharedGF n (3 / 2) / _ = _
  rw [shared_three h₁]; field_simp

private lemma removable {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (pgfForm n) (𝓝[≠] (3 / 2))
      (𝓝 (((n : ℝ) + 1) / ((n : ℝ) - 1) * ((harmonic (n + 1) : ℝ) - 3 / 2))) := by
  let f (s : ℝ) := sharedGF n s / ((n : ℝ) * (n - 1))
  have e (s : ℝ) : pairExpectation r n (fun a b => s ^ (commonEvents a b).dropLast.length) = f s :=
    pair_bridge hr (by omega : 1 ≤ n) (fun a => s ^ a.dropLast.length)
  rw [← pgf_special hr hn, e]
  have cont : Continuous f := (continuous_shared n).div_const _
  apply (tendsto_nhdsWithin_of_tendsto_nhds cont.continuousAt).congr'
  have pos : ∀ᶠ s in 𝓝[≠] (3 / 2 : ℝ), 0 < s :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2))
  filter_upwards [self_mem_nhdsWithin, pos] with s hne hs
  rw [← e, pgf_pair hr hn hs hne]

private lemma limits {r : ℝ} (hr : 0 < r) :
    Tendsto (ancestorMean r) atTop (𝓝 2) ∧
    Asymptotics.IsEquivalent atTop (tipVariance r) (fun n : ℕ => 2 * log n) ∧
    Tendsto (ancestorVariance r) atTop (𝓝 6) ∧ Asymptotics.IsEquivalent atTop
      (fun n : ℕ => treeExpectation r n (fun t => (totalArea n t : ℝ)))
      (fun n : ℕ => 2 * (n : ℝ) ^ 2 * log n) := by
  have nat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lg := tendsto_log_atTop.comp nat
  have den : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop :=
    by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1) nat
  have jl : Tendsto h₂ atTop (𝓝 (⨆ n, h₂ n)) := by
    apply tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => by
      rw [Jnext]
      exact le_add_of_nonneg_right (by positivity))
    refine ⟨∑' k : ℕ, 1 / (k : ℝ) ^ 2, ?_⟩; rintro _ ⟨n, rfl⟩
    exact (sub_le_self _ zero_le_one).trans <|
      (summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _ (fun _ _ => by positivity)
  have nz : ∀ᶠ n : ℕ in atTop, log (n : ℝ) ≠ 0 := (lg.eventually_gt_atTop 0).mono fun _ h => h.ne'
  have rel : Tendsto (fun n : ℕ => h₁ n / log n) atTop (𝓝 1) := by
    have e := (tendsto_harmonic_sub_log.sub_const 1).div_atTop lg
    have E := e.add_const 1; rw [zero_add] at E; apply E.congr'
    filter_upwards [nz] with n hn; dsimp [h₁]; field_simp; ring
  have pwr (k : ℕ) : Tendsto (fun n : ℕ => (log n) ^ k / ((n : ℝ) - 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (tendsto_pow_log_div_mul_add_atTop 1 (-1) k one_ne_zero).comp nat
  have small (k : ℕ) : Tendsto (fun n : ℕ => (h₁ n) ^ k / ((n : ℝ) - 1)) atTop (𝓝 0) := by
    have E := (rel.pow k).mul (pwr k); simp only [one_pow, one_mul] at E
    apply E.congr'; filter_upwards [nz] with n hn
    rw [div_pow]; field_simp
  have s₁ : Tendsto (fun n : ℕ => h₁ n / ((n : ℝ) - 1)) atTop (𝓝 0) := by simpa using small 1
  have ratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have E := (den.const_div_atTop 2).add_const 1; simp only [zero_add] at E
    apply E.congr'; filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
    field_simp [sub_ne_zero.mpr hn'.ne']; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have E := tendsto_const_nhds (x := (2 : ℝ)) |>.sub (s₁.const_mul 4)
    simp only [mul_zero, sub_zero] at E; apply E.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [(finite_pair hr hn).1]
    dsimp [h₁]
    have h : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    field_simp [sub_ne_zero.mpr h.ne']; ring
  · apply (Asymptotics.isEquivalent_iff_tendsto_one
      (nz.mono fun _ h => mul_ne_zero (by norm_num) h)).mpr
    have E := rel.sub ((jl.div_atTop lg).const_mul 2); simp only [mul_zero, sub_zero] at E
    apply E.congr'; filter_upwards [eventually_ge_atTop 1] with n hn
    change _ = tipVariance r n / _
    rw [(finite_tip hr hn).2.1]
    dsimp only [h₁, h₂, Function.comp_apply]
    ring
  · have E := (((tendsto_const_nhds (x := (6 : ℝ))).sub ((ratio.mul (small 2)).const_mul 8)).sub
      (s₁.const_mul 4)).add ((jl.div_atTop den).const_mul 8)
    simp only [mul_zero, sub_zero, add_zero] at E; apply E.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have nn : (n : ℝ) - 1 ≠ 0 := by linarith
    rw [(finite_pair hr hn).2]; field_simp [nn]
  · have hnz : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 := (nat.eventually_gt_atTop 0).mono fun _ h => h.ne'
    apply (Asymptotics.isEquivalent_iff_tendsto_one _).mpr
    · have inv := lg.const_div_atTop 1
      have E := (((nat.const_div_atTop 1).add_const 1).mul (rel.add inv)).sub (lg.const_div_atTop 2)
      simp only [zero_add, add_zero, one_mul, sub_zero] at E; apply E.congr'
      filter_upwards [eventually_ge_atTop 1, hnz, nz] with n hn nn ln
      change _ = treeExpectation r n _ / _
      rw [(finite_tip hr hn).2.2]
      dsimp [h₁]; field_simp; ring
    · filter_upwards [hnz, nz] with n nn ln
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nn)) ln

-- Proof idea: grow the actual ranked tree one uniformly selected split at a time. A split adds
-- one event to both daughter lineages. For distinct old leaves the shared prefix is unchanged;
-- for the new sister pair it is the parent's lineage followed by the new event. Averaging these
-- updates gives recurrences for tip and pair statistics, including the exceptional PGF value
-- without division by its vanishing denominator.
/-- Speciation counts on a positive-rate pure-birth Yule tree conditioned on its number of
extant tips, using the embedded uniform-splitting topology law. The single-tip count is edge
depth; the pair count excludes the MRCA event. Single-tip statements require `n ≥ 1`, and
pair statements require `n ≥ 2` and uniform distinct-tip sampling. Independent event marks
have parameter `0 ≤ p ≤ 1`. Finite sampling spaces give finite moments and PGFs for every
`s > 0`. Counts and their laws are independent of the positive speciation rate.

The product notation agrees with its Gamma-function characterization for `y > -1`.
The pair PGF at `s = 3/2` is `(n+1)/(n-1) * (H_{n+1} - 3/2)`, the removable limit of the
ordinary expression; this corrects the printed special case in equation (11). Total area
uses edge-count distance.

K. Bartoszek, "Quantifying the effects of anagenetic and cladogenetic evolution",
arXiv:1305.2378 (2013), Section 2, Lemma 2.1, Theorem 2.1, the moment and total-area formulas,
and Appendix A, https://doi.org/10.48550/arXiv.1305.2378.
Published in Mathematical Biosciences 254 (2014), 42–57,
https://doi.org/10.1016/j.mbs.2014.06.002. -/
public theorem speciation_counts (rate : ℝ) (hrate : 0 < rate) :
    (∀ μ : ℝ, 0 < μ → treeExpectation μ = treeExpectation rate) ∧
    (∀ (n : ℕ) (y : ℝ), -1 < y →
      bProduct n y = Real.Gamma ((n : ℝ) + 1) * Real.Gamma (y + 1) /
        Real.Gamma ((n : ℝ) + y + 1)) ∧
    pairExpectation rate 3 (fun a b => (3 / 2 : ℝ) ^ (commonEvents a b).dropLast.length) =
      7 / 6 ∧
    (∀ n : ℕ, 1 ≤ n →
      (∀ s : ℝ, 0 < s →
        tipExpectation rate n (fun a => s ^ a.length) =
          1 / ((n : ℝ) * bProduct (n - 1) (2 * s - 1))) ∧
      tipMean rate n = 2 * (harmonic n : ℝ) - 2 ∧
      tipVariance rate n =
        2 * ((harmonic n : ℝ) - 1 - 2 * (harmonicSecond n - 1)) ∧
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        markExpectation n p (fun m =>
          tipExpectation rate n (fun a => (markedCount n m a : ℝ))) = p * tipMean rate n) ∧
      treeExpectation rate n (fun t => (totalArea n t : ℝ)) =
        2 * (n : ℝ) * ((n : ℝ) + 1) * (harmonic n : ℝ) - 4 * (n : ℝ) ^ 2) ∧
    (∀ n : ℕ, 2 ≤ n →
      (∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
        pairExpectation rate n (fun a b => if (commonEvents a b).getLastD 0 = k then 1 else 0) =
          2 * ((n : ℝ) + 1) / (((n : ℝ) - 1) * ((k : ℝ) + 1) * ((k : ℝ) + 2))) ∧
      (∀ s : ℝ, 0 < s → s ≠ 3 / 2 →
        pairExpectation rate n (fun a b => s ^ (commonEvents a b).dropLast.length) =
          (((n : ℝ) + 1) - 2 / ((n : ℝ) * bProduct (n - 1) (2 * s - 1))) /
            (((n : ℝ) - 1) * (3 - 2 * s))) ∧
      pairExpectation rate n (fun a b => (3 / 2 : ℝ) ^ (commonEvents a b).dropLast.length) =
        ((n : ℝ) + 1) / ((n : ℝ) - 1) * ((harmonic (n + 1) : ℝ) - 3 / 2) ∧
      Tendsto (fun s : ℝ =>
          (((n : ℝ) + 1) - 2 / ((n : ℝ) * bProduct (n - 1) (2 * s - 1))) /
            (((n : ℝ) - 1) * (3 - 2 * s)))
        (𝓝[≠] (3 / 2 : ℝ))
        (𝓝 (((n : ℝ) + 1) / ((n : ℝ) - 1) * ((harmonic (n + 1) : ℝ) - 3 / 2))) ∧
      ancestorMean rate n = 4 * ((n : ℝ) - (harmonic n : ℝ)) / ((n : ℝ) - 1) - 2 ∧
      ancestorVariance rate n =
        6 - 8 * ((n : ℝ) + 1) * ((harmonic n : ℝ) - 1) ^ 2 / ((n : ℝ) - 1) ^ 2 -
          4 * ((harmonic n : ℝ) - 1) / ((n : ℝ) - 1) +
          8 * (harmonicSecond n - 1) / ((n : ℝ) - 1) ∧
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        markExpectation n p (fun m => pairExpectation rate n (fun a b =>
          (markedCount n m (commonEvents a b).dropLast : ℝ))) = p * ancestorMean rate n)) ∧
    Tendsto (ancestorMean rate) atTop (𝓝 2) ∧
    Asymptotics.IsEquivalent atTop (tipVariance rate) (fun n : ℕ => 2 * Real.log n) ∧
    Tendsto (ancestorVariance rate) atTop (𝓝 6) ∧
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => treeExpectation rate n (fun t => (totalArea n t : ℝ)))
      (fun n : ℕ => 2 * (n : ℝ) ^ 2 * Real.log n) := by
  refine ⟨fun μ hμ => ?_, fun n y hy => Bgamma hy n, ?_, ?_, ?_, limits hrate⟩
  · funext n f
    simp [treeExpectation, hμ, hrate]
  · rw [pgf_special hrate (by decide : 2 ≤ 3)]
    norm_num [harmonic_succ, harmonic]
  · intro n hn
    obtain ⟨mean, var, area⟩ := finite_tip hrate hn
    refine ⟨fun s hs => ?_, mean, var, fun p _ _ => (mark_both hrate hn p).1, area⟩
    rw [tip_bridge hrate]; change tipGF n s / _ = _
    rw [tipGF_eq hn hs]; ring
  · intro n hn
    have h₁ : 1 ≤ n := by omega
    have h₂ : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have nz : (n : ℝ) ≠ 0 := by linarith
    have dz : (n : ℝ) - 1 ≠ 0 := by linarith
    refine ⟨fun k hk hkn => ?_, fun s hs he => pgf_pair hrate hn hs he, pgf_special hrate hn,
      removable hrate hn, (finite_pair hrate hn).1, (finite_pair hrate hn).2,
      fun p _ _ => (mark_both hrate h₁ p).2⟩
    rw [pair_bridge hrate h₁ (fun a => if a.getLastD 0 = k then 1 else 0), rank_mass h₁ hk,
      ite_eq_left (show k < n by omega)]
    field_simp

end WantedExt.Biology.SpeciationCountsWanted
