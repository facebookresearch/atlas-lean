/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.CollessIndex
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # Second moments of recursive indices of random binary trees

Count each nontrivial unordered tree twice by ordering its two subtrees. Distinct leaf labels
keep the two orders different even for subtrees of equal size. -/

@[expose] public section

namespace WantedExt.Biology.YuleSecondMomentWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped BigOperators

/-- Descendant-leaf counts, with one entry for each internal vertex of a planar drawing. -/
def internalLeafCounts : PlaneTree ℕ → Multiset ℕ
  | .leaf _ => 0
  | .node l r =>
      (l.leaves.card + r.leaves.card) ::ₘ (internalLeafCounts l + internalLeafCounts r)

private theorem internalLeafCounts_swap {s t : PlaneTree ℕ} (h : PlaneTree.Swap s t) :
    internalLeafCounts s = internalLeafCounts t := by
  induction h with
  | root l r => simp [internalLeafCounts, add_comm]
  | left r h ih => simp only [internalLeafCounts, swap_leaves h, ih]
  | right l h ih => simp only [internalLeafCounts, swap_leaves h, ih]

/-- The concrete Yule probability formula `2^(n-1)/n! * ∏ᵥ 1/(κ(v)-1)` on unordered,
distinctly labeled rooted binary trees, where `κ(v)` counts the leaves below internal vertex `v`.
The product is independent of the chosen planar drawing. Normalization is a conclusion below.
Source: Cardona, Mir and Rosselló (2012), equation (1),
https://doi.org/10.48550/arXiv.1202.6573. -/
noncomputable def yuleLaw (X : Finset ℕ) : RootedBinaryTree X → ℝ :=
  RootedBinaryTree.lift
    (fun t => (2 : ℝ) ^ (X.card - 1) / (Nat.factorial X.card : ℝ) *
      ((internalLeafCounts t).map (fun k : ℕ => 1 / ((k : ℝ) - 1))).prod)
    (fun h => by simp only [internalLeafCounts_swap h])

/-- A real-valued index on unordered rooted binary trees. -/
def TreeIndex := (X : Finset ℕ) → RootedBinaryTree X → ℝ

/-- A tree index `I` is recursive with symmetric toll `f` when it is unchanged by relabeling the
leaves along any injective map of labels, `f(a, b) = f(b, a)` for all `a, b`, and for trees `l` and
`r` on disjoint nonempty label sets `X` and `Y`, the tree joining them at a new root has index
`I(l) + I(r) + f(|X|, |Y|)`. -/
def IsRecursive (I : TreeIndex) (f : ℕ → ℕ → ℝ) : Prop :=
  (∀ (X : Finset ℕ) (e : ℕ ↪ ℕ) (t : RootedBinaryTree X),
    I (X.map e) (RootedBinaryTree.relabel e t) = I X t) ∧
  (∀ a b : ℕ, f a b = f b a) ∧
  (∀ (X Y : Finset ℕ) (_hX : X.Nonempty) (_hY : Y.Nonempty) (h : Disjoint X Y)
    (l : RootedBinaryTree X) (r : RootedBinaryTree Y),
    I (X.disjUnion Y h) (RootedBinaryTree.join h l r) =
      I X l + I Y r + f X.card Y.card)

/-- The `r`th moment under the concrete Yule weights on leaf labels `{1, …, n}`.
The tree space is finite; the unused zero-leaf moment is set to zero. -/
noncomputable def yuleMoment (I : TreeIndex) (r n : ℕ) : ℝ :=
  if (Finset.Icc 1 n).Nonempty then
    ∑' t : RootedBinaryTree (Finset.Icc 1 n),
      yuleLaw (Finset.Icc 1 n) t * I (Finset.Icc 1 n) t ^ r
  else 0

/-- The toll difference `ε(a,b) = f(a,b+1) - f(a,b)`. -/
def epsilon (f : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ := f a (b + 1) - f a b

/-- The mean difference `R(j) = E[I_{j+1}] - E[I_j]`. -/
noncomputable def meanIncrement (I : TreeIndex) (j : ℕ) : ℝ :=
  yuleMoment I 1 (j + 1) - yuleMoment I 1 j


noncomputable section

open Finset
private abbrev Tree := @RootedBinaryTree ℕ

private noncomputable instance treeFintype (X : Finset ℕ) : Fintype (Tree X) := by
  classical
  by_cases h : X.Nonempty
  · have : Finite (Tree X) := Nat.finite_of_card_ne_zero <| by
      rw [nat_card_rootedBinaryTree X h]; exact (Nat.doubleFactorial_pos _).ne'
    exact Fintype.ofFinite _
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; exact Fintype.ofIsEmpty

/-! ### Counting ordered root splits

Forget the label-set index to compare subtrees with a priori different labels. The unordered
child pair determines an ordered split once we know which side contains a distinguished label.
-/

private abbrev Raw := Quot (@PlaneTree.Swap ℕ)
private def forget {X : Finset ℕ} : Tree X → Raw :=
  Quotient.lift (fun p ↦ Quot.mk _ p.val) (fun _ _ h ↦ Quot.eqvGen_sound h)

private lemma forget_inj {X : Finset ℕ} : Function.Injective (forget (X := X)) := by
  intro t u
  induction t using Quotient.ind with | _ t =>
  induction u using Quotient.ind with | _ u =>
  exact fun h ↦ Quotient.sound (Quot.eqvGen_exact h)

private def rawLeaves : Raw → Multiset ℕ := Quot.lift PlaneTree.leaves (fun _ _ h ↦ swap_leaves h)
private lemma raw_labels {X : Finset ℕ} (t : Tree X) : rawLeaves (forget t) = X.val :=
  Quotient.inductionOn t fun u ↦ u.property

private def children : Raw → Option (Sym2 Raw) :=
  Quot.lift (fun | .leaf _ => none | .node l r => some s(Quot.mk _ l, Quot.mk _ r)) <| by
    intro s t h
    cases h with
    | root l r => exact congrArg some Sym2.eq_swap
    | left r h => simp only [Quot.sound h]
    | right l h => simp only [Quot.sound h]

private abbrev Split (X : Finset ℕ) := (A : ↥X.powerset) × (Tree A.val × Tree (X \ A.val))

private def transport {X Y : Finset ℕ} (h : X = Y) (t : Tree X) : Tree Y := h ▸ t
private lemma forget_transport {X Y : Finset ℕ} (h : X = Y) (t : Tree X) :
    forget (transport h t) = forget t := by subst Y; rfl

private lemma cover {X : Finset ℕ} (A : ↥X.powerset) :
    A.val.disjUnion (X \ A.val) disjoint_sdiff = X := by
  rw [disjUnion_eq_union, union_sdiff_of_subset (mem_powerset.mp A.property)]

private def assemble {X : Finset ℕ} (z : Split X) : Tree X :=
  transport (cover z.1) (RootedBinaryTree.join disjoint_sdiff z.2.1 z.2.2)

private lemma assemble_children {X : Finset ℕ} (z : Split X) :
    children (forget (assemble z)) = some s(forget z.2.1, forget z.2.2) := by
  rcases z with ⟨A, l, r⟩; simp only [assemble, forget_transport]
  induction l using Quotient.ind with | _ l =>
  induction r using Quotient.ind with | _ r => rfl

private lemma split_ext {X : Finset ℕ} {z v : Split X}
    (h : forget z.2.1 = forget v.2.1) (h' : forget z.2.2 = forget v.2.2) : z = v := by
  rcases z with ⟨⟨A, ha⟩, l, r⟩; rcases v with ⟨⟨B, hb⟩, s, u⟩
  obtain rfl : A = B := Finset.val_inj.mp <| (raw_labels l).symm.trans
    ((congrArg rawLeaves h).trans (raw_labels s))
  obtain rfl := forget_inj (show forget l = forget s from h)
  obtain rfl := forget_inj (show forget r = forget u from h'); rfl

private lemma orient_inj {X : Finset ℕ} {a : ℕ} (ha : a ∈ X) : Function.Injective
    (fun z : Split X ↦ (assemble z, decide (a ∈ z.1.val))) := by
  intro z v e
  have h := congrArg (fun p : Tree X × Bool ↦ children (forget p.1)) e
  simp only [assemble_children, Option.some.injEq, Sym2.eq_iff] at h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
  · exact split_ext h₁ h₂
  · have E := congrArg rawLeaves h₁
    simp only [raw_labels, Finset.val_inj] at E
    have H := decide_eq_decide.mp (congrArg Prod.snd e)
    rw [E, mem_sdiff] at H; tauto

private lemma draw_split {X : Finset ℕ} (l r : PlaneTree ℕ)
    (eq : l.leaves + r.leaves = X.val) : ∃ z : Split X,
    forget (assemble z) = Quot.mk _ (.node l r) ∧ z.1.val.val = l.leaves := by
  have nd := Multiset.nodup_add.mp (eq ▸ X.nodup : (l.leaves + r.leaves).Nodup)
  let A : Finset ℕ := ⟨l.leaves, nd.1⟩
  let B : Finset ℕ := ⟨r.leaves, nd.2.1⟩
  have dis : Disjoint A B := Finset.disjoint_val.mp nd.2.2
  have union : A ∪ B = X := by rw [← disjUnion_eq_union _ _ dis]; exact Finset.val_inj.mp eq
  have sub : A ⊆ X := union ▸ subset_union_left
  have diff : X \ A = B := union ▸ union_sdiff_cancel_left dis
  let i : ↥X.powerset := ⟨A, mem_powerset.mpr sub⟩
  let u : Tree A := ⟦(⟨l, rfl⟩ : PlaneTree.On A)⟧
  let v : Tree (X \ A) := ⟦(⟨r, by rw [diff]⟩ : PlaneTree.On (X \ A))⟧
  refine ⟨⟨i, u, v⟩, ?_, rfl⟩
  rw [assemble, forget_transport]; rfl

private lemma orient_surj {X : Finset ℕ} (hx : 2 ≤ X.card) {a : ℕ} (ha : a ∈ X) :
    Function.Surjective (fun z : Split X ↦ (assemble z, decide (a ∈ z.1.val))) := by
  rintro ⟨t, b⟩
  induction t using Quotient.ind with | _ t =>
  obtain ⟨s, e⟩ := t
  cases s with
  | leaf k =>
    have h := congrArg Multiset.card e
    simp [PlaneTree.leaves] at h; omega
  | node l r =>
    change l.leaves + r.leaves = X.val at e
    obtain ⟨p, hp, ap⟩ := draw_split l r e
    obtain ⟨q, hq, aq⟩ := draw_split r l ((add_comm ..).trans e)
    have hp' : assemble p = ⟦(⟨.node l r, e⟩ : PlaneTree.On X)⟧ := forget_inj hp
    have hq' : assemble q = ⟦(⟨.node l r, e⟩ : PlaneTree.On X)⟧ :=
      forget_inj (hq.trans (Quot.sound (.root l r)).symm)
    have mem : a ∈ l.leaves ∨ a ∈ r.leaves := Multiset.mem_add.mp (e ▸ ha : a ∈ l.leaves + r.leaves)
    have dis := Multiset.nodup_add.mp (e ▸ X.nodup : (l.leaves + r.leaves).Nodup)
    have sep : a ∈ l.leaves → a ∉ r.leaves := fun h ↦ Multiset.disjoint_left.mp dis.2.2 h
    have ap' : a ∈ p.1.val ↔ a ∈ l.leaves := by change a ∈ p.1.val.val ↔ _; rw [ap]
    have aq' : a ∈ q.1.val ↔ a ∈ r.leaves := by change a ∈ q.1.val.val ↔ _; rw [aq]
    cases b <;> rcases mem with hl | hr
    · exact ⟨q, Prod.ext hq' (by simp [aq', sep hl])⟩
    · exact ⟨p, Prod.ext hp' (by simp [ap', show a ∉ l.leaves from fun h ↦ sep h hr])⟩
    · exact ⟨p, Prod.ext hp' (by simp [ap', hl])⟩
    · exact ⟨q, Prod.ext hq' (by simp [aq', hr])⟩

private lemma double_count {X : Finset ℕ} (hx : 2 ≤ X.card) (F : Tree X → ℝ) :
    (∑ A : ↥X.powerset, ∑ l : Tree A.val, ∑ r : Tree (X \ A.val), F (assemble ⟨A, l, r⟩)) =
      2 * ∑ t, F t := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  let e : Split X ≃ Tree X × Bool := Equiv.ofBijective _ ⟨orient_inj ha, orient_surj hx ha⟩
  have hh := e.sum_comp (fun p ↦ F p.1)
  change (∑ z : Split X, F (assemble z)) = _ at hh
  simpa only [Fintype.sum_sigma, Fintype.sum_prod_type, Fintype.sum_bool, ← two_mul,
    Finset.mul_sum] using hh

/-! ### The concrete weights and their normalization -/

private def prodWeight (t : PlaneTree ℕ) : ℝ :=
  ((internalLeafCounts t).map (fun k : ℕ ↦ 1 / ((k : ℝ) - 1))).prod

private lemma prod_node (l r : PlaneTree ℕ) : prodWeight (.node l r) =
    (1 / ((l.leaves.card : ℝ) + r.leaves.card - 1)) * (prodWeight l * prodWeight r) := by
  simp [prodWeight, internalLeafCounts, Multiset.map_add, Multiset.prod_add]

private lemma prod_nonneg (t : PlaneTree ℕ) : 0 ≤ prodWeight t := by
  induction t with
  | leaf a => simp [prodWeight, internalLeafCounts]
  | node l r hl hr =>
    rw [prod_node]; apply mul_nonneg _ (mul_nonneg hl hr)
    have h (u : PlaneTree ℕ) : 1 ≤ u.leaves.card := Nat.pos_of_ne_zero <| by
      simpa only [ne_eq, Multiset.card_eq_zero] using u.leaves_ne_zero
    have h₁ : (1 : ℝ) ≤ l.leaves.card := by exact_mod_cast h l
    have h₂ : (1 : ℝ) ≤ r.leaves.card := by exact_mod_cast h r
    exact div_nonneg zero_le_one (by linarith)

private lemma mass_nonneg {X : Finset ℕ} (t : Tree X) : 0 ≤ yuleLaw X t := by
  induction t using Quotient.ind with | _ p =>
  exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (prod_nonneg p.val)

private lemma coefficient (k j : ℕ) (hk : 0 < k) (hj : 0 < j) :
    (2 : ℝ) ^ (k + j - 1) / (k + j).factorial / ((k : ℝ) + j - 1) =
      2 / (((k : ℝ) + j - 1) * (k + j).choose k) * ((2 : ℝ) ^ (k - 1) / k.factorial) *
        ((2 : ℝ) ^ (j - 1) / j.factorial) := by
  have hc : (0 : ℝ) < (k + j).choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ k + j)
  have hf : (((k + j).choose k : ℕ) : ℝ) * k.factorial * j.factorial = (k + j).factorial := by
    exact_mod_cast (by simpa using Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ k + j))
  have hd : (0 : ℝ) < k + j - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < k + j by omega))
  rw [show k + j - 1 = (k - 1) + (j - 1) + 1 by omega, pow_succ, pow_add]
  rw [← hf]; field_simp

private lemma join_mass {X Y : Finset ℕ} (hx : X.Nonempty) (hy : Y.Nonempty) (h : Disjoint X Y)
    (l : Tree X) (r : Tree Y) : yuleLaw (X.disjUnion Y h) (RootedBinaryTree.join h l r) =
      2 / ((((X.card + Y.card : ℕ) : ℝ) - 1) * (Nat.choose (X.card + Y.card) X.card : ℝ)) *
        yuleLaw X l * yuleLaw Y r := by
  induction l using Quotient.ind with | _ l =>
  induction r using Quotient.ind with | _ r =>
  change (2 : ℝ) ^ (_ - 1) / _ * prodWeight (.node l.val r.val) =
    _ * ((2 : ℝ) ^ (_ - 1) / _ * prodWeight l.val) *
      ((2 : ℝ) ^ (_ - 1) / _ * prodWeight r.val)
  simp only [card_disjUnion, prod_node, l.property, r.property, Finset.card_val, Nat.cast_add]
  have hh := coefficient X.card Y.card (card_pos.mpr hx) (card_pos.mpr hy)
  linear_combination (prodWeight l.val * prodWeight r.val) * hh

private lemma labels_nonempty {X : Finset ℕ} (t : Tree X) : X.Nonempty := by
  by_contra! he
  subst X; exact isEmptyElim t

private lemma assemble_formula {X : Finset ℕ} (A : ↥X.powerset) (l : Tree A.val)
    (r : Tree (X \ A.val)) : yuleLaw X (assemble ⟨A, l, r⟩) =
      2 / (((X.card : ℝ) - 1) * (X.card.choose A.val.card : ℝ)) *
        yuleLaw A.val l * yuleLaw (X \ A.val) r := by
  have tr {U V : Finset ℕ} (e : U = V) (t : Tree U) : yuleLaw V (transport e t) = yuleLaw U t := by
    subst V; rfl
  have h := join_mass (labels_nonempty l) (labels_nonempty r) disjoint_sdiff l r
  have size : A.val.card + (X \ A.val).card = X.card := by
    rw [card_sdiff_of_subset (mem_powerset.mp A.2)]
    exact Nat.add_sub_of_le (card_le_card (mem_powerset.mp A.2))
  rw [size] at h; exact (tr (cover A) _).trans h

-- Before grouping by size, each subset contributes its two subtree sums. Grouping cancels
-- the binomial denominator against the number of subsets of that size.
private lemma root_sum {X : Finset ℕ} (hx : 2 ≤ X.card) (F : Tree X → ℝ) (g : ℕ → ℝ)
    (cond : ∀ (A : ↥X.powerset), A.val.Nonempty → (X \ A.val).Nonempty →
      (∑ l : Tree A.val, ∑ r : Tree (X \ A.val),
        yuleLaw A.val l * yuleLaw (X \ A.val) r * F (assemble ⟨A, l, r⟩)) = g A.val.card) :
    (∑ t : Tree X, yuleLaw X t * F t) = 1 / ((X.card : ℝ) - 1) * ∑ k ∈ Icc 1 (X.card - 1), g k := by
  classical
  let n := X.card
  let val (k : ℕ) := if k ∈ Icc 1 (n - 1) then 2 / (((n : ℝ) - 1) * (n.choose k : ℝ)) * g k else 0
  have piece (A : ↥X.powerset) :
      (∑ l : Tree A.val, ∑ r : Tree (X \ A.val),
        yuleLaw X (assemble ⟨A, l, r⟩) * F (assemble ⟨A, l, r⟩)) =
        val A.val.card := by
    have hd := mem_powerset.mp A.2
    have hc := card_sdiff_of_subset hd
    by_cases hi : A.val.card ∈ Icc 1 (n - 1)
    · have hm := mem_Icc.mp hi
      have cc := cond A (card_pos.mp (by omega)) (card_pos.mp (by dsimp [n] at hm; omega))
      rw [show val A.val.card = _ from ite_eq_left hi, ← cc, mul_sum]
      apply sum_congr rfl; intro l _; rw [mul_sum]; apply sum_congr rfl; intro r _
      rw [assemble_formula]; dsimp only [n]; ring
    · rw [show val A.val.card = 0 from ite_eq_right hi]
      apply sum_eq_zero; intro l _; apply sum_eq_zero; intro r _
      have h₁ := card_pos.mpr (labels_nonempty l); have h₂ := card_pos.mpr (labels_nonempty r)
      exact (hi (mem_Icc.mpr ⟨h₁, by dsimp [n]; omega⟩)).elim
  have both := double_count hx (fun t ↦ yuleLaw X t * F t)
  simp only [piece] at both
  rw [sum_coe_sort X.powerset (fun A ↦ val A.card), sum_powerset_apply_card] at both
  change (∑ k ∈ range (n + 1), n.choose k • val k) = _ at both
  have hd : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n from hx))
  have point (k : ℕ) : n.choose k • val k =
      if k ∈ Icc 1 (n - 1) then (2 / ((n : ℝ) - 1)) * g k else 0 := by
    dsimp only [val]; split_ifs with h
    · have hk := (mem_Icc.mp h).2
      have pos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
      rw [nsmul_eq_mul]; field_simp
    · simp
  simp_rw [point] at both
  rw [← sum_filter] at both
  have sets : (range (n + 1)).filter (fun k ↦ k ∈ Icc 1 (n - 1)) = Icc 1 (n - 1) := by
    ext; simp; omega
  rw [sets, ← mul_sum] at both
  change _ = 1 / ((n : ℝ) - 1) * ∑ k ∈ Icc 1 (n - 1), g k
  linear_combination - both / 2

private lemma singleton_norm (a : ℕ) : (∑ t : Tree {a}, yuleLaw {a} t) = 1 := by
  let leaf : Tree {a} := ⟦(⟨.leaf a, rfl⟩ : PlaneTree.On {a})⟧
  have card : Fintype.card (Tree {a}) = 1 := by
    rw [← Nat.card_eq_fintype_card, nat_card_rootedBinaryTree _ (singleton_nonempty a)]; simp
  have eq := Fintype.card_le_one_iff.mp card.le
  rw [sum_eq_single leaf (fun t _ ne ↦ (ne (eq t leaf)).elim) (by simp)]
  change (2 : ℝ) ^ ((({a} : Finset ℕ).card) - 1) / (({a} : Finset ℕ).card.factorial) *
    prodWeight (.leaf a) = 1
  simp [prodWeight, internalLeafCounts]

private lemma normalize (X : Finset ℕ) (hx : X.Nonempty) : (∑ t, yuleLaw X t) = 1 := by
  classical
  generalize eq : X.card = n
  induction n using Nat.strong_induction_on generalizing X with | ind n ih =>
  have pos := card_pos.mpr hx
  by_cases small : X.card = 1
  · obtain ⟨a, rfl⟩ := card_eq_one.mp small; exact singleton_norm a
  · have big : 2 ≤ X.card := by omega
    have h := root_sum big (fun _ ↦ 1) (fun _ ↦ 1) (by
      intro A ha hb
      have hd := card_sdiff_of_subset (mem_powerset.mp A.2)
      have pa := card_pos.mpr ha; have pb := card_pos.mpr hb
      have la := ih A.val.card (by omega) A.val ha rfl
      have lb := ih (X \ A.val).card (by omega) _ hb rfl
      simp only [mul_one, ← mul_sum, lb, la])
    have hd : (X.card : ℝ) - 1 ≠ 0 :=
      ne_of_gt (sub_pos.mpr (by exact_mod_cast (show 1 < X.card from big)))
    simpa [Nat.card_Icc, Nat.sub_add_cancel (by omega : 1 ≤ X.card),
      Nat.cast_sub (by omega : 1 ≤ X.card), hd] using h

/-! ### Relabeling and the square of a recursive index -/

private def mapRaw (f : ℕ → ℕ) : Raw → Raw :=
  Quot.map (PlaneTree.relabel f) (fun _ _ h ↦ h.relabel f)

private lemma map_forget {X : Finset ℕ} (e : ℕ ↪ ℕ) (t : Tree X) :
    forget (t.relabel e) = mapRaw e (forget t) := by
  induction t using Quotient.ind with | _ t => rfl

private lemma perm_raw (p : Equiv.Perm ℕ) (u : Raw) : mapRaw p.symm (mapRaw p u) = u := by
  induction u using Quot.ind with | _ s =>
  apply congrArg (Quot.mk _)
  induction s with
  | leaf => simp [PlaneTree.relabel]
  | node l r hl hr => simp [PlaneTree.relabel, hl, hr]

private lemma relabel_bij {X : Finset ℕ} (hx : X.Nonempty) (e : Equiv.Perm ℕ) :
    Function.Bijective (RootedBinaryTree.relabel (X := X) e.toEmbedding) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro t u h; apply forget_inj
    have hh := congrArg (fun s ↦ mapRaw e.symm (forget s)) h
    simpa only [map_forget, Equiv.coe_toEmbedding, perm_raw] using hh
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, nat_card_rootedBinaryTree X hx,
      nat_card_rootedBinaryTree _ hx.map, card_map]

private lemma counts_relabel (p : ℕ ↪ ℕ) (t : PlaneTree ℕ) :
    internalLeafCounts (t.relabel p) = internalLeafCounts t := by
  induction t with
  | leaf => rfl
  | node l r hl hr => simp [PlaneTree.relabel, internalLeafCounts, hl, hr]

private lemma relabel_mass {X : Finset ℕ} (p : ℕ ↪ ℕ) (t : Tree X) :
    yuleLaw (X.map p) (t.relabel p) = yuleLaw X t := by
  induction t using Quotient.ind with | _ t =>
  change (2 : ℝ) ^ (_ - 1) / _ * prodWeight (t.val.relabel p) = _ * prodWeight t.val
  simp [prodWeight, counts_relabel, card_map]

private lemma sum_moment {I : TreeIndex} {f : ℕ → ℕ → ℝ} (hi : IsRecursive I f)
    {X : Finset ℕ} (hx : X.Nonempty) (r : ℕ) :
    (∑ t, yuleLaw X t * I X t ^ r) = yuleMoment I r X.card := by
  classical
  let U := Icc 1 X.card
  have card : U.card = X.card := by simp [U, Nat.card_Icc]
  have hu : U.Nonempty := nonempty_Icc.mpr (card_pos.mpr hx)
  change _ = if U.Nonempty then ∑' t : Tree U, yuleLaw U t * I U t ^ r else 0
  rw [ite_eq_left hu, tsum_fintype]
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq X U card.symm
  let R := Equiv.ofBijective _ (relabel_bij hx e)
  have eq' : (∑ t : Tree X, yuleLaw X t * I X t ^ r) =
      ∑ t : Tree (X.map e.toEmbedding), yuleLaw _ t * I _ t ^ r :=
    Fintype.sum_equiv R _ _ fun t ↦ by
      change _ = yuleLaw _ (t.relabel _) * I _ (t.relabel _) ^ r
      rw [relabel_mass, hi.1]
  exact eq'.trans (he ▸ rfl)

private lemma square_product {L R : Type*} [Fintype L] [Fintype R]
    (p x : L → ℝ) (q y : R → ℝ) (c : ℝ) (hp : ∑ l, p l = 1) (hq : ∑ r, q r = 1) :
    (∑ l, ∑ r, p l * q r * (x l + y r + c) ^ 2) =
      (∑ l, p l * x l ^ 2) + (∑ r, q r * y r ^ 2) +
        2 * c * (∑ l, p l * x l) + 2 * c * (∑ r, q r * y r) +
        2 * (∑ l, p l * x l) * (∑ r, q r * y r) + c ^ 2 := by
  have term l r : p l * q r * (x l + y r + c) ^ 2 =
      (p l * x l ^ 2) * q r + p l * (q r * y r ^ 2) +
      (2 * c) * ((p l * x l) * q r) + (2 * c) * (p l * (q r * y r)) +
      2 * ((p l * x l) * (q r * y r)) + c ^ 2 * (p l * q r) := by ring
  simp_rw [term, sum_add_distrib]; simp only [← mul_sum, hq, mul_one]
  simp only [← sum_mul, hp, one_mul]; ring

private lemma index_assemble {I : TreeIndex} {f : ℕ → ℕ → ℝ} (hi : IsRecursive I f)
    {X : Finset ℕ} (A : ↥X.powerset) (l : Tree A.val) (r : Tree (X \ A.val)) :
    I X (assemble ⟨A, l, r⟩) =
      I A.val l + I (X \ A.val) r + f A.val.card (X.card - A.val.card) := by
  have tr {U V : Finset ℕ} (eq : U = V) (t : Tree U) : I V (transport eq t) = I U t := by
    subst V; rfl
  rw [assemble, tr, hi.2.2 _ _ (labels_nonempty l) (labels_nonempty r),
    card_sdiff_of_subset (mem_powerset.mp A.2)]

private lemma reflect (n : ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ Icc 1 (n - 1), g (n - k)) = ∑ k ∈ Icc 1 (n - 1), g k := by
  have h (k : ℕ) (hk : k ∈ Icc 1 (n - 1)) : n - k ∈ Icc 1 (n - 1) := by
    simp only [mem_Icc] at *; omega
  have inv (k : ℕ) (hk : k ∈ Icc 1 (n - 1)) : n - (n - k) = k := by
    simp only [mem_Icc] at hk; omega
  exact sum_bij' (fun k _ ↦ n - k) (fun k _ ↦ n - k) h h inv inv (fun _ _ ↦ rfl)

private def term (m q : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (n k : ℕ) :=
  2 * q k + 4 * f k (n - k) * m k + 2 * m k * m (n - k) + f k (n - k) ^ 2

private lemma moment_sum {I : TreeIndex} {f : ℕ → ℕ → ℝ} (hi : IsRecursive I f)
    (n : ℕ) (hn : 2 ≤ n) : yuleMoment I 2 n = 1 / ((n : ℝ) - 1) *
      ∑ k ∈ Icc 1 (n - 1), term (yuleMoment I 1) (yuleMoment I 2) f n k := by
  let X := Icc 1 n
  have hX : X.Nonempty := nonempty_Icc.mpr (by omega)
  have size : X.card = n := by simp [X, Nat.card_Icc]
  let m := yuleMoment I 1
  let q := yuleMoment I 2
  let cost (k : ℕ) := 2 * f k (n - k) * m k
  let full (k : ℕ) := q k + q (n - k) + cost k + cost (n - k) +
    2 * m k * m (n - k) + f k (n - k) ^ 2
  have avg := root_sum (X := X) (by omega) (fun t ↦ I X t ^ 2) full (by
    intro A ha hb
    let B := X \ A.val
    have hB : B.card = n - A.val.card :=
      (card_sdiff_of_subset (mem_powerset.mp A.2)).trans (by rw [size])
    have hk : A.val.card ≤ n := size ▸ card_le_card (mem_powerset.mp A.2)
    simp_rw [index_assemble hi, size]
    have prod := square_product (yuleLaw A.val) (I A.val) (yuleLaw B) (I B)
      (f A.val.card (n - A.val.card)) (normalize _ ha) (normalize _ hb)
    have mean {U : Finset ℕ} (hu : U.Nonempty) : (∑ t, yuleLaw U t * I U t) = m U.card :=
      by simpa only [pow_one] using sum_moment hi hu 1
    rw [sum_moment hi ha 2, sum_moment hi hb 2, mean ha, mean hb, hB] at prod
    dsimp only [full, cost, q]
    rw [Nat.sub_sub_self hk, hi.2.1 (n - A.val.card) A.val.card]
    exact prod)
  rw [sum_moment hi hX 2, size] at avg; rw [avg]; congr 1
  simp only [full, term, sum_add_distrib]; rw [reflect n q, reflect n cost]
  dsimp only [cost, m, q]; simp only [mul_assoc, ← mul_sum]; ring

-- Subtract the two sum recursions *after* clearing their denominators. The scaled identity
-- at one is zero on both sides, so this subtraction also covers the boundary n = 2.
private lemma difference (m q : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (hm : m 1 = 0)
    (rec : ∀ n, 2 ≤ n → q n = 1 / ((n : ℝ) - 1) * ∑ k ∈ Icc 1 (n - 1), term m q f n k)
    (n : ℕ) (hn : 2 ≤ n) :
    q n = (n : ℝ) / ((n : ℝ) - 1) * q (n - 1) +
      4 / ((n : ℝ) - 1) * (∑ k ∈ Icc 1 (n - 2), epsilon f k (n - 1 - k) * m k) +
      4 / ((n : ℝ) - 1) * f (n - 1) 1 * m (n - 1) +
      2 / ((n : ℝ) - 1) * (∑ k ∈ Icc 1 (n - 2), m k * (m (n - k - 1 + 1) - m (n - k - 1))) +
      f (n - 1) 1 ^ 2 / ((n : ℝ) - 1) +
      1 / ((n : ℝ) - 1) * (∑ k ∈ Icc 1 (n - 2), (f k (n - k) ^ 2 - f k (n - k - 1) ^ 2)) := by
  let T := Icc 1 (n - 2)
  have scaled (j : ℕ) (hj : 1 ≤ j) : ((j : ℝ) - 1) * q j = ∑ k ∈ Icc 1 (j - 1), term m q f j k := by
    rcases eq_or_lt_of_le hj with e | h
    · subst j; simp
    · have den : (j : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast h))
      rw [rec j h]; field_simp
  have prev := scaled (n - 1) (by omega)
  have now := scaled n (by omega)
  rw [show n - 1 - 1 = n - 2 by omega] at prev
  have last : ∑ k ∈ Icc 1 (n - 1), term m q f n k =
      (∑ k ∈ T, term m q f n k) + term m q f n (n - 1) := by
    have h := sum_Icc_succ_top (by omega : 1 ≤ n - 2 + 1) (term m q f n)
    simpa only [show n - 2 + 1 = n - 1 by omega, T] using h
  rw [last] at now
  have edge : term m q f n (n - 1) =
      2 * q (n - 1) + 4 * f (n - 1) 1 * m (n - 1) + f (n - 1) 1 ^ 2 := by
    simp [term, show n - (n - 1)=1 by omega, hm]
  rw [edge] at now
  have delta : (∑ k ∈ T, term m q f n k) - (∑ k ∈ T, term m q f (n - 1) k) =
      4 * (∑ k ∈ T, epsilon f k (n - 1 - k) * m k) +
      2 * (∑ k ∈ T, m k * (m (n - k - 1 + 1) - m (n - k - 1))) +
      ∑ k ∈ T, (f k (n - k) ^ 2 - f k (n - k - 1) ^ 2) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; apply sum_congr rfl; intro k hk
    have hk' := (mem_Icc.mp hk).2
    have e₁ : n - 1 - k = n - k - 1 := by omega
    have e₂ : n - k - 1 + 1 = n - k := by omega
    simp only [term, epsilon, e₁, e₂]; ring
  change ((_ : ℝ) - 1) * q (n - 1) = ∑ k ∈ T, term m q f (n - 1) k at prev
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at prev
  have den : (n : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast (show 1 < n from hn)))
  dsimp only [T] at delta prev now; field_simp; linarith only [delta, prev, now]

/-- **Recursive shape indices and the Yule second-moment recursion.**
The concrete Yule weights are nonnegative and normalized on every nonempty finite label
set, and satisfy the splitting rule for trees on disjoint nonempty label sets. For every
recursive real-valued shape index with symmetric toll `f`, their second moment satisfies the
sum recursion for every `n ≥ 2`. If the singleton mean is zero, it also satisfies the first-order
recursion, with `epsilon` and `meanIncrement` representing the toll and mean differences.
No singleton normalization of the index is required for the general second-moment recursion.
The source's invariance under isomorphisms and leaf relabelings is encoded by the tree quotient
and `IsRecursive`; finiteness makes all moments finite without integrability assumptions.

Source: G. Cardona, A. Mir and F. Rosselló, *Exact formulas for the variance of several balance
indices under the Yule model*, [arXiv:1202.6573v2](https://arxiv.org/pdf/1202.6573v2),
§2.1, equation (1) and Lemma 1 (p. 4); §3, Lemma 3 and Corollary 1 (pp. 6–9).
The root splitting formula is stated there on a subset of the standard label set and its
complement; here it also applies to arbitrary disjoint nonempty finite label sets. -/
public theorem yule_secondMoment_recursion :
    (∀ (X : Finset ℕ) (_hX : X.Nonempty),
      (∀ t : RootedBinaryTree X, 0 ≤ yuleLaw X t) ∧
        (∑' t : RootedBinaryTree X, yuleLaw X t) = 1) ∧
    (∀ (X Y : Finset ℕ) (_hX : X.Nonempty) (_hY : Y.Nonempty) (h : Disjoint X Y)
      (l : RootedBinaryTree X) (r : RootedBinaryTree Y),
      yuleLaw (X.disjUnion Y h) (RootedBinaryTree.join h l r) =
        2 / ((((X.card + Y.card : ℕ) : ℝ) - 1) *
          (Nat.choose (X.card + Y.card) X.card : ℝ)) * yuleLaw X l * yuleLaw Y r) ∧
    (∀ (I : TreeIndex) (f : ℕ → ℕ → ℝ) (_hRecursive : IsRecursive I f),
      let m := yuleMoment I 1
      let q := yuleMoment I 2
      ∀ (n : ℕ) (_hn : 2 ≤ n),
        (q n = 1 / ((n : ℝ) - 1) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            (2 * q k + 4 * f k (n - k) * m k +
              2 * m k * m (n - k) + f k (n - k) ^ 2)) ∧
        (m 1 = 0 →
          q n = (n : ℝ) / ((n : ℝ) - 1) * q (n - 1) +
            4 / ((n : ℝ) - 1) *
              (∑ k ∈ Finset.Icc 1 (n - 2), epsilon f k (n - 1 - k) * m k) +
            4 / ((n : ℝ) - 1) * f (n - 1) 1 * m (n - 1) +
            2 / ((n : ℝ) - 1) *
              (∑ k ∈ Finset.Icc 1 (n - 2), m k * meanIncrement I (n - k - 1)) +
            f (n - 1) 1 ^ 2 / ((n : ℝ) - 1) +
            1 / ((n : ℝ) - 1) *
              (∑ k ∈ Finset.Icc 1 (n - 2),
                (f k (n - k) ^ 2 - f k (n - k - 1) ^ 2)))) := by
  refine ⟨fun X hx ↦ ⟨mass_nonneg, ?_⟩, fun _ _ hx hy h l r ↦ join_mass hx hy h l r, ?_⟩
  · rw [tsum_fintype]; exact normalize X hx
  · intro I f hi
    dsimp only
    intro n hn
    exact ⟨moment_sum hi n hn, fun hm ↦ difference _ _ f hm (moment_sum hi) n hn⟩

end
end WantedExt.Biology.YuleSecondMomentWanted
