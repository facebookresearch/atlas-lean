/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Counting all pivotal leaves of recursive ternary majority -/

@[expose] public section

open Finset Filter
open scoped Topology

namespace MathlibExt.GameTheory.RecursivePivots

/-- **Complete ternary leaf labelings.**
At height zero a labeling is one Boolean sign. At height $h+1$ it is an ordered triple of
height-$h$ labelings. Thus uniform counting on this finite type means independent fair
signs at all $3^h$ leaves of the height-$h$ tree.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Example 9.1.3, p. 172, defines the ternary tree; §9.3.1, pp. 175–176, uses uniform leaf signs.
The product representation is used here. -/
def Board : ℕ → Type
  | 0 => Bool
  | h+1 => Board h × Board h × Board h

instance boardFinite : (h : ℕ) → Fintype (Board h)
  | 0 => inferInstanceAs (Fintype Bool)
  | h+1 => let _ := boardFinite h; inferInstanceAs (Fintype (Board h × Board h × Board h))

/-- **Leaf addresses in recursive majority.**
At depth $h$, each leaf address records $h$ successive choices among three children.
A three-way sum encodes each choice; at depth zero the address type is a singleton.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Example 9.1.3, p. 172, specifies the tree; the address representation is defined here. -/
def Leaf : ℕ → Type
  | 0 => Unit
  | h+1 => Leaf h ⊕ (Leaf h ⊕ Leaf h)

instance leafFinite : (h : ℕ) → Fintype (Leaf h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h+1 => let _ := leafFinite h; inferInstanceAs (Fintype (Leaf h ⊕ (Leaf h ⊕ Leaf h)))

/-- **Root sign of recursive ternary majority.**
On any Boolean labeling of the complete ternary tree of natural height $h$, propagate signs
upward by taking the majority of the three children. At height zero the output is the leaf.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Example 9.1.3, p. 172, gives this recursion. -/
def root : (h : ℕ) → Board h → Bool
  | 0, x => x
  | h+1, (x,y,z) => if root h x = root h y then root h x else root h z

/-- **Flip exactly one ternary-tree leaf.**
Given a complete height-$h$ Boolean leaf labeling and a leaf address, negate the sign at
that address alone without changing any other leaf.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§9.3.1, pp. 175–176, tests the effect of changing one leaf. The recursive update is defined here. -/
def flip : (h : ℕ) → Board h → Leaf h → Board h
  | 0, x, _ => !x
  | h+1, (x,y,z), .inl i => (flip h x i, y, z)
  | h+1, (x,y,z), .inr (.inl i) => (x, flip h y i, z)
  | h+1, (x,y,z), .inr (.inr i) => (x, y, flip h z i)

/-- **Number of pivotal leaves for one labeling.**
For a complete ternary tree of natural height $h$ with fixed Boolean leaf signs, count all
addresses where flipping that one sign changes the recursively computed root majority.
This is a statistic of the full labeling, not the number of queries made by an algorithm.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§9.3.1, pp. 175–176, analyzes a specified leaf's probability of being pivotal. Here the
simultaneous count of all such leaves on one labeling is studied. -/
def pivotalCount (h : ℕ) (x : Board h) : ℕ :=
  ∑ i : Leaf h, if root h (flip h x i) ≠ root h x then 1 else 0

private abbrev majority (a b c : Bool) := if a = b then a else c
private abbrev diff (a b : Bool) : ℕ := if a ≠ b then 1 else 0

private theorem children (h : ℕ) (x y z : Board h) : pivotalCount (h+1) (x,y,z) =
    (if root h y = root h z then 0 else pivotalCount h x) +
    ((if root h x = root h z then 0 else pivotalCount h y) +
    (if root h x = root h y then 0 else pivotalCount h z)) := by
  have first (a b c d : Bool) : diff (majority d b c) (majority a b c) =
      if b = c then 0 else diff d a := by decide +revert
  have second (a b c d : Bool) : diff (majority a d c) (majority a b c) =
      if a = c then 0 else diff d b := by decide +revert
  have third (a b c d : Bool) : diff (majority a b d) (majority a b c) =
      if a = b then 0 else diff d c := by decide +revert
  change (∑ i : Leaf h ⊕ (Leaf h ⊕ Leaf h), diff (root (h+1) (flip (h+1) (x,y,z) i))
    (majority (root h x) (root h y) (root h z))) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [flip, root, first, second, third]
  by_cases a : root h x = root h y <;> by_cases b : root h x = root h z <;>
    by_cases c : root h y = root h z <;> simp [a,b,c,pivotalCount,diff]

private noncomputable def gen (z : ℝ) : ℕ → ℝ
  | 0 => z
  | h+1 => (1 + 3 * (gen z h)^2) / 4

private theorem gen_one (h : ℕ) : gen 1 h = 1 := by induction h with
  | zero => rfl
  | succ h ih => norm_num [gen, ih]

private noncomputable def avg {A : Type*} [Fintype A] (f : A → ℝ) := (∑ a, f a) / Fintype.card A
private def mark (h : ℕ) (b : Bool) (z : ℝ) (x : Board h) : ℝ :=
  if root h x = b then z ^ pivotalCount h x else 0

private theorem avg_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by simp [avg, sum_add_distrib, add_div]

private theorem avg_triple {A : Type*} [Fintype A] (f g k : A → ℝ) :
    avg (fun p : A × A × A => f p.1 * g p.2.1 * k p.2.2) = avg f * avg g * avg k := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← mul_sum, ← sum_mul]
  ring

private theorem split_mark (h : ℕ) (b : Bool) (z : ℝ) (p : Board h × Board h × Board h) :
    mark (h+1) b z p =
      mark h b 1 p.1 * mark h b 1 p.2.1 * mark h b 1 p.2.2 +
      mark h (!b) 1 p.1 * mark h b z p.2.1 * mark h b z p.2.2 +
      mark h b z p.1 * mark h (!b) 1 p.2.1 * mark h b z p.2.2 +
      mark h b z p.1 * mark h b z p.2.1 * mark h (!b) 1 p.2.2 := by
  rcases p with ⟨x,y,w⟩
  cases b <;> cases a : root h x <;> cases d : root h y <;> cases c : root h w <;>
    simp [mark, root, children, a,d,c, pow_add]

private theorem mean_mark (h : ℕ) (b : Bool) (z : ℝ) :
    avg (mark h b z) = gen z h / 2 := by
  induction h generalizing b z with
  | zero =>
    change ((∑ x : Bool, if x = b then z ^ pivotalCount 0 x else 0) / (Fintype.card Bool : ℝ)) = z/2
    have size : Fintype.card (Leaf 0) = 1 := rfl
    cases b <;> simp [pivotalCount, root, flip, size]
  | succ h ih =>
    change avg (fun p : Board h × Board h × Board h => mark (h+1) b z p) = _
    simp only [split_mark, avg_add, avg_triple, ih, gen_one, gen]; ring

/-- **Probability generating function for the pivotal-leaf count.**
On a complete ternary majority tree of height $h$ with independent fair Boolean leaf labels,
let $K$ count the leaves whose individual flip changes the root. This is the uniform average
of $z^K$ over full labelings, defined for every real $z$, with $0^0=1$.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Example 9.1.3, p. 172, and §9.3.1, pp. 175–176, specify the tree and use fair signs. The
counting generating function of the joint set of pivotal leaves is defined here. -/
noncomputable def pivotalPGF (h : ℕ) (z : ℝ) : ℝ :=
  (∑ x : Board h, z ^ pivotalCount h x) / Fintype.card (Board h)

private theorem pgf_eq (h : ℕ) (z : ℝ) : pivotalPGF h z = gen z h := by
  have split (x : Board h) : z ^ pivotalCount h x = mark h false z x + mark h true z x := by
    cases e : root h x <;> simp [mark, e]
  change avg (fun x : Board h => z ^ pivotalCount h x) = _
  simp only [split, avg_add, mean_mark]; ring

/-- **Exact recursion for the full pivotal-count law and either root sign.**
For independent fair leaf labels on the complete ternary majority tree, let $F_h(z)$ be the
probability generating function of its pivotal-leaf count $K$. For all real $z$ it satisfies
$F_0(z)=z$ and $F_{h+1}(z)=(1+3F_h(z)^2)/4$. For either Boolean sign $b$, the uniform mean
of $z^K$ times the indicator that the root is $b$ equals $F_h(z)/2$. Thus conditioning on
either root sign leaves the pivotal-count law unchanged. The count refers to flips in a full
configuration, not to the length of a play.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Example 9.1.3, p. 172, defines recursive ternary majority. In §9.3.1, pp. 175–176, the
pivotality argument follows one leaf to the root; the full-count recursion and marked law
are derived here. -/
theorem pivotal_count_recursion (h : ℕ) (z : ℝ) (b : Bool) :
    pivotalPGF 0 z = z ∧ pivotalPGF (h+1) z = (1 + 3 * pivotalPGF h z ^ 2) / 4 ∧
    (∑ x : Board h, if root h x = b then z ^ pivotalCount h x else 0) / (Fintype.card (Board h) : ℝ)
      = pivotalPGF h z / 2 := by
  simp only [pgf_eq]
  exact ⟨rfl, rfl, mean_mark h b z⟩

private def reverseSigns : (h : ℕ) → Board h ≃ Board h
  | 0 => ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  | h+1 => (reverseSigns h).prodCongr ((reverseSigns h).prodCongr (reverseSigns h))

private theorem root_reverse (h : ℕ) (x : Board h) : root h (reverseSigns h x) = !root h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    obtain ⟨a,b,c⟩ := x
    change (if root h (reverseSigns h a) = root h (reverseSigns h b)
      then root h (reverseSigns h a) else root h (reverseSigns h c)) = _
    simp only [ih, root]; split <;> simp_all

private theorem count_reverse (h : ℕ) (x : Board h) :
    pivotalCount h (reverseSigns h x) = pivotalCount h x := by
  induction h with
  | zero => cases x <;> decide
  | succ h ih =>
    obtain ⟨a,b,c⟩ := x
    change pivotalCount (h+1) (reverseSigns h a, reverseSigns h b, reverseSigns h c) = _
    have notEq (i j : Bool) : ((!i) = !j) ↔ i = j := by decide +revert
    simp only [children, root_reverse, notEq, ih]

/-- **Exact sign symmetry in every pivotal-count class.**
On the complete ternary majority tree of height $h$, take all Boolean leaf labelings with
exactly $k$ pivotal leaves, where pivotal means that a single flip changes the root. For
every natural $k$, exactly half of these labelings have either prescribed root sign. This
also holds for empty classes, without conditioning on an event of probability zero.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Example 9.1.3, p. 172, and §9.3.1, pp. 175–176, concern the recursive majority of fair
signs and single-leaf influence. The exact class-by-class symmetry is proved here. -/
theorem count_class_symmetry (h k : ℕ) (b : Bool) :
    let C := univ.filter (fun x : Board h => pivotalCount h x = k)
    2 * (C.filter (fun x => root h x = b)).card = C.card := by
  intro C
  have eq : (C.filter (fun x => root h x = b)).card = (C.filter (fun x => root h x ≠ b)).card :=
    card_equiv (reverseSigns h) fun x => by
      simp only [C, mem_filter, mem_univ, true_and, root_reverse, count_reverse]
      cases root h x <;> cases b <;> simp
  rw [two_mul, eq]
  exact (congrArg (· + (C.filter (fun x => root h x ≠ b)).card) eq.symm).trans
    (card_filter_add_card_filter_not (s := C) (fun x => root h x = b))

private theorem error_bound (h : ℕ) :
    0 ≤ gen 0 h ∧ 0 ≤ 1/3 - gen 0 h ∧ 1/3 - gen 0 h ≤ (1/3)*(1/2)^h := by
  induction h with
  | zero => norm_num [gen]
  | succ h ih =>
    have eq : 1/3 - gen 0 (h+1) = (1/3 - gen 0 h) * (1/4 + 3/4 * gen 0 h) := by
      rw [gen]; ring
    have factor : 0 ≤ 1/4 + 3/4 * gen 0 h := by linarith [ih.1]
    have capped : 1/4 + 3/4 * gen 0 h ≤ 1/2 := by linarith [ih.2.1]
    refine ⟨by rw [gen]; positivity, eq ▸ mul_nonneg ih.2.1 factor, ?_⟩
    rw [eq, pow_succ, ← mul_assoc]
    exact mul_le_mul ih.2.2 capped factor (by positivity)

/-- **Probability of no pivotal leaf tends to one third.**
Let $q_h$ be the fraction of full fair-sign labelings of a height-$h$ complete ternary
majority tree in which no individual leaf flip can change the root. Then $q_0=0$,
$q_{h+1}=(1+3q_h^2)/4$, and $0\le 1/3-q_h\le (1/3)2^{-h}$. In particular the limit is
$1/3$, not one, even though the influence of every specified leaf tends to zero.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§9.3.1, pp. 175–176, computes a single leaf's influence in the tree from Example 9.1.3,
p. 172. The no-pivotal-leaf probability, its limit, and its error bound are derived here. -/
theorem no_pivotal_limit :
    let q (h : ℕ) := (∑ x : Board h, if pivotalCount h x = 0 then (1 : ℝ) else 0) /
      Fintype.card (Board h)
    q 0 = 0 ∧ (∀ h, q (h+1) = (1 + 3 * q h ^ 2)/4) ∧
    (∀ h, 0 ≤ 1/3 - q h ∧ 1/3 - q h ≤ (1/3)*(1/2)^h) ∧
    Tendsto q atTop (𝓝 (1/3)) := by
  intro q
  have hq (h : ℕ) : q h = gen 0 h := by
    rw [← pgf_eq]; unfold pivotalPGF q; congr 1; apply sum_congr rfl; intro x _
    by_cases h0 : pivotalCount h x = 0 <;> simp [h0]
  refine ⟨by rw [hq]; rfl, fun h => by rw [hq, hq, gen], fun h => hq h ▸ (error_bound h).2, ?_⟩
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1)
  have lower : Tendsto (fun h : ℕ => 1/3 - (1/3 : ℝ)*(1/2)^h) atTop (𝓝 (1/3 : ℝ)) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1/3 : ℝ))).sub (hr.const_mul (1/3 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds
  · intro h; rw [hq]; linarith [(error_bound h).2.2]
  · intro h; rw [hq]; linarith [(error_bound h).2.1]

end MathlibExt.GameTheory.RecursivePivots
