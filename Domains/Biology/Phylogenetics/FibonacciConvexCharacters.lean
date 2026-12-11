/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Tree.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
# Fibonacci counts of convex characters

Subdivide an edge of the unrooted binary tree and draw its two branches below the subdivision
vertex. The taxa are the distinct leaf positions, not the interior vertex labels. A character
is an unordered partition of these positions. It is convex precisely when its blocks can be
separated by cutting edges. The choice of cuts is *not* part of the character.

At most one block can meet both children: its connecting subtree uses their common parent.
Keep either a partition, or a partition with a distinguished block that can reach the parent.
The latter stores its distinguished block separately. This gives a disjoint decomposition of
actual leaf partitions, including when singleton states are forbidden. In the generating
polynomial a completed state has weight `X`; an unfinished state passing through the parent
has weight `e`, with multiplication rule `e² = X + e`.

## Reference

S. Kelk and G. Stamoulis, *A note on convex characters, Fibonacci numbers and exponential-time
algorithms*, Advances in Applied Mathematics 84 (2017), 34–46. https://doi.org/10.1016/j.aam.2016.10.003
-/

@[expose] public section

namespace Phylogenetics.ConvexCharacter

open Finset Polynomial

/-- A nonempty set of leaf positions in a planar binary tree. `tip` selects the sole taxon
at a leaf; `left` and `right` select a nonempty set within just one child; `both` selects
nonempty sets on both sides. Thus a block records its taxa, not paths chosen to connect them.
Sources: Kelk and Stamoulis (2017), §2 (states as blocks of a taxon partition). -/
inductive Block where
  | tip
  | left (a : Block)
  | right (b : Block)
  | both (a b : Block)
  deriving DecidableEq

private abbrev Parts := Multiset Block
private abbrev Marked := Parts × Block
private abbrev Tables := Finset Parts × Finset Marked

private def apart (p : Parts × Parts) : Parts := p.1.map Block.left + p.2.map Block.right

private def join (p : Marked × Marked) : Parts :=
  .both p.1.2 p.2.2 ::ₘ apart (p.1.1, p.2.1)

private def leftMark (p : Marked × Parts) : Marked := (apart (p.1.1, p.2), .left p.1.2)
private def rightMark (p : Parts × Marked) : Marked := (apart (p.1, p.2.1), .right p.2.2)
private def bothMark (p : Marked × Marked) : Marked := (apart (p.1.1, p.2.1), .both p.1.2 p.2.2)

private def pairs {α β γ : Type} [DecidableEq γ] (f : α × β → γ)
    (s : Finset α) (t : Finset β) : Finset γ := (s ×ˢ t).image f

private def combine (l r : Tables) : Tables :=
  (pairs apart l.1 r.1 ∪ pairs join l.2 r.2,
    pairs leftMark l.2 r.1 ∪ pairs rightMark l.1 r.2 ∪ pairs bothMark l.2 r.2)

private def tables (singletons : Bool) : BinaryTree Unit → Tables
  | .nil => (if singletons then {{Block.tip}} else ∅, {(0, .tip)})
  | .node _ l r => combine (tables singletons l) (tables singletons r)

/-- The convex characters on the tree obtained by suppressing the degree-two root of `t`,
represented as unordered partitions of its leaf positions. At a single leaf the sole partition
is a singleton. If `singletons` is false every block must contain at least two leaves.
Across a binary split, either the two partitions stay separate, or one block from each side
reaches the split vertex and those two blocks form a single state.
Sources: Kelk and Stamoulis (2017), §§2 and 4, equation (4). -/
def characters (t : BinaryTree Unit) (singletons : Bool) : Finset (Multiset Block) :=
  (tables singletons t).1

private def projL : Block → Option Block
  | .left a => some a
  | _ => none

private def projR : Block → Option Block
  | .right a => some a
  | _ => none

private def projPair : Block → Option (Block × Block)
  | .both a b => some (a, b)
  | _ => none

private lemma filterNone {α β : Type} (s : Multiset α) :
    s.filterMap (fun _ => (none : Option β)) = 0 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons x s ih => simpa [Multiset.filterMap_cons] using ih

@[simp] private lemma projL_apart (p : Parts × Parts) : (apart p).filterMap projL = p.1 := by
  simp only [apart, Multiset.filterMap_add, Multiset.filterMap_map]
  change p.1.filterMap some + p.2.filterMap (fun _ => none) = _
  rw [Multiset.filterMap_some, filterNone, add_zero]

@[simp] private lemma projR_apart (p : Parts × Parts) : (apart p).filterMap projR = p.2 := by
  simp only [apart, Multiset.filterMap_add, Multiset.filterMap_map]
  change p.1.filterMap (fun _ => none) + p.2.filterMap some = _
  rw [Multiset.filterMap_some, filterNone, zero_add]

@[simp] private lemma projPair_apart (p : Parts × Parts) : (apart p).filterMap projPair = 0 := by
  simp only [apart, Multiset.filterMap_add, Multiset.filterMap_map]
  change p.1.filterMap (fun _ => none) + p.2.filterMap (fun _ => none) = _
  rw [filterNone, filterNone, add_zero]

private lemma apart_inj : Function.Injective apart := by
  intro x y h
  exact Prod.ext (by simpa using congrArg (Multiset.filterMap projL) h)
    (by simpa using congrArg (Multiset.filterMap projR) h)

private lemma apart_ne_join (x y) : apart x ≠ join y := by
  intro h
  simpa [join, Multiset.filterMap_cons, projPair] using congrArg (Multiset.filterMap projPair) h

private lemma join_inj : Function.Injective join := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩ eq
  have hl : a = e := by
    simpa [join, Multiset.filterMap_cons, projL] using congrArg (Multiset.filterMap projL) eq
  have hr : c = g := by
    simpa [join, Multiset.filterMap_cons, projR] using congrArg (Multiset.filterMap projR) eq
  have hb : b = f ∧ d = h := by
    simpa [join, Multiset.filterMap_cons, projPair] using congrArg (Multiset.filterMap projPair) eq
  obtain ⟨rfl, rfl⟩ := hb
  cases hl
  cases hr
  rfl

private lemma leftMark_inj : Function.Injective leftMark := by
  rintro ⟨⟨a,b⟩,c⟩ ⟨⟨e,f⟩,g⟩ eq
  obtain ⟨h, rfl⟩ := (show apart (a,c) = apart (e,g) ∧ b = f by simpa [leftMark] using eq)
  simpa using apart_inj h

private lemma rightMark_inj : Function.Injective rightMark := by
  rintro ⟨a,⟨b,c⟩⟩ ⟨e,⟨f,g⟩⟩ eq
  obtain ⟨h, rfl⟩ := (show apart (a,b) = apart (e,f) ∧ c = g by simpa [rightMark] using eq)
  simpa using apart_inj h

private lemma bothMark_inj : Function.Injective bothMark := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩ eq
  obtain ⟨hp, rfl, rfl⟩ := (show apart (a,c) = apart (e,g) ∧ b = f ∧ d = h by
    simpa [bothMark] using eq)
  simpa using apart_inj hp

private lemma disjoint_pairs {α β γ δ ε : Type} [DecidableEq ε] {f : α × β → ε}
    {g : γ × δ → ε} (h : ∀ x y, f x ≠ g y) (s t u v) :
    Disjoint (pairs f s t) (pairs g u v) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hy
  exact h a b hb.symm

private abbrev Poly := Polynomial ℕ
private noncomputable def mass {α : Type} (s : Finset α) (size : α → ℕ) : Poly :=
  ∑ a ∈ s, X ^ size a

private lemma mass_union {α : Type} [DecidableEq α] {s t : Finset α} (h : Disjoint s t)
    (w : α → ℕ) : mass (s ∪ t) w = mass s w + mass t w := Finset.sum_union h

private lemma mass_pairs {α β γ : Type} [DecidableEq γ] (f : α × β → γ)
    (hf : Function.Injective f) (s : Finset α) (t : Finset β) (w : γ → ℕ)
    (u : α → ℕ) (v : β → ℕ) (k : ℕ) (hw : ∀ a b, w (f (a,b)) = u a + v b + k) :
    mass (pairs f s t) w = mass s u * mass t v * X ^ k := by
  classical
  simp only [mass, pairs, Finset.sum_image (fun _ _ _ _ h => hf h), Finset.sum_product,
    hw, pow_add, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private noncomputable def polys (p : Tables) : Poly × Poly :=
  (mass p.1 Multiset.card, mass p.2 (fun a => a.1.card))

private noncomputable def times (p q : Poly × Poly) : Poly × Poly :=
  (p.1 * q.1 + X * p.2 * q.2, p.2 * q.1 + p.1 * q.2 + p.2 * q.2)

private lemma polys_combine (l r : Tables) : polys (combine l r) = times (polys l) (polys r) := by
  have hd₁ := disjoint_pairs apart_ne_join l.1 r.1 l.2 r.2
  have hd₂ := disjoint_pairs (f := leftMark) (g := rightMark)
    (fun _ _ h => by cases congrArg Prod.snd h) l.2 r.1 l.1 r.2
  have hd₃ := disjoint_pairs (f := leftMark) (g := bothMark)
    (fun _ _ h => by cases congrArg Prod.snd h) l.2 r.1 l.2 r.2
  have hd₄ := disjoint_pairs (f := rightMark) (g := bothMark)
    (fun _ _ h => by cases congrArg Prod.snd h) l.1 r.2 l.2 r.2
  have h₁ := mass_pairs apart apart_inj l.1 r.1 Multiset.card Multiset.card Multiset.card 0
    (by simp [apart])
  have h₂ := mass_pairs join join_inj l.2 r.2 Multiset.card (fun a => a.1.card)
    (fun a => a.1.card) 1 (by simp [join, apart])
  have h₃ := mass_pairs leftMark leftMark_inj l.2 r.1 (fun a => a.1.card) (fun a => a.1.card)
    Multiset.card 0 (by simp [leftMark, apart])
  have h₄ := mass_pairs rightMark rightMark_inj l.1 r.2 (fun a => a.1.card) Multiset.card
    (fun a => a.1.card) 0 (by simp [rightMark, apart])
  have h₅ := mass_pairs bothMark bothMark_inj l.2 r.2 (fun a => a.1.card) (fun a => a.1.card)
    (fun a => a.1.card) 0 (by simp [bothMark, apart])
  simp only [polys, combine, times, mass_union hd₁, mass_union hd₂,
    mass_union (Finset.disjoint_union_left.mpr ⟨hd₃, hd₄⟩), h₁, h₂, h₃, h₄, h₅,
    pow_zero, pow_one, mul_one]
  congr 2
  ring

private noncomputable def powers : ℕ → Poly × Poly
  | 0 => (1, 0)
  | n + 1 => (X * (powers n).2, (powers n).1 + (powers n).2)

private lemma powers_add (m n : ℕ) : powers (m+n) = times (powers m) (powers n) := by
  induction n with
  | zero => simp [times, powers]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [powers, ih, times]
    apply Prod.ext <;> dsimp <;> ring

private def width (singletons : Bool) : ℕ := if singletons then 2 else 1

private lemma polys_tables (s : Bool) (t : BinaryTree Unit) :
    polys (tables s t) = powers (width s * t.numLeaves) := by
  induction t with
  | nil => cases s <;> simp [tables, polys, mass, width, powers, BinaryTree.numLeaves]
  | node _ l r hl hr => rw [tables, polys_combine, hl, hr, BinaryTree.numLeaves,
      Nat.mul_add, powers_add]

private lemma eval_powers (n : ℕ) : (powers (n+1)).1.eval 1 = Nat.fib n ∧
    (powers (n+1)).2.eval 1 = Nat.fib (n+1) := by
  induction n with
  | zero => simp [powers]
  | succ n ih =>
    change (X * (powers (n+1)).2).eval 1 = _ ∧ ((powers (n+1)).1 + (powers (n+1)).2).eval 1 = _
    simp [ih.1, ih.2, Nat.fib_add_two]

private lemma total (s : Bool) (t : BinaryTree Unit) :
    (characters t s).card = Nat.fib (width s * t.numLeaves - 1) := by
  have h := congrArg (fun p : Poly × Poly => p.1.eval 1) (polys_tables s t)
  have hp : 0 < width s * t.numLeaves := Nat.mul_pos (by cases s <;> decide) t.numLeaves_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [hm] at h ⊢
  change (mass (characters t s) Multiset.card).eval 1 = _ at h
  rw [(eval_powers m).1] at h
  simpa [mass, Polynomial.eval_finsetSum] using h

private lemma coeff_powers (n j : ℕ) : ((powers (n+1)).2).coeff j = (n-j).choose j := by
  induction n using Nat.twoStepInduction generalizing j with
  | zero => cases j <;> simp [powers, Polynomial.coeff_one, AddMonoidAlgebra.coeff_one]
  | one => cases j with
    | zero => simp [powers]
    | succ j => simp [powers, Polynomial.coeff_one, AddMonoidAlgebra.coeff_one]
  | more n ih₀ ih₁ =>
    change (((X * (powers (n+1)).2) + (powers (n+2)).2) : Poly).coeff j = _
    rw [Polynomial.coeff_add, ih₁]
    cases j with
    | zero => simp
    | succ j =>
      rw [Polynomial.coeff_X_mul, ih₀]
      by_cases h : j ≤ n
      · rw [show n+1-(j+1) = n-j by omega, show n+2-(j+1) = (n-j)+1 by omega,
          Nat.choose_succ_succ']
      · have hj : 0 < j := by omega
        rw [Nat.choose_eq_zero_of_lt (show n-j < j by omega),
          Nat.choose_eq_zero_of_lt (show n+1-(j+1) < j+1 by omega),
          Nat.choose_eq_zero_of_lt (show n+2-(j+1) < j+1 by omega)]

private lemma byStates (s : Bool) (t : BinaryTree Unit) (hn : 2 ≤ t.numLeaves) (r : ℕ)
    (hr : 1 ≤ r) : ((characters t s).filter (fun p => p.card = r)).card =
      (width s * t.numLeaves - r - 1).choose (r-1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hw : 1 ≤ width s := by cases s <;> decide
  have hbig : 2 ≤ width s * t.numLeaves :=
    le_trans hn (Nat.le_mul_of_pos_left _ hw)
  obtain ⟨n, he⟩ : ∃ n, width s * t.numLeaves = n+2 := ⟨_, (Nat.sub_add_cancel hbig).symm⟩
  have h := congrArg (fun p : Poly × Poly => p.1.coeff (j+1)) (polys_tables s t)
  rw [he] at h ⊢
  change (mass (characters t s) Multiset.card).coeff (j+1) = (powers (n+2)).1.coeff (j+1) at h
  rw [show (powers (n+2)).1 = X * (powers (n+1)).2 from rfl, Polynomial.coeff_X_mul,
    coeff_powers] at h
  have heq : n + 2 - (j + 1) - 1 = n-j := by omega
  simpa [mass, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, eq_comm, heq] using h

/-- On an edge-rooted drawing `t` of a binary phylogenetic tree, the number of all convex
leaf partitions is `F(2n − 1)`, where `n` is its number of leaves. The formula also holds
for the one-leaf drawing, for which the only partition consists of one singleton.
Sources: Kelk and Stamoulis (2017), Theorem 3; the one-leaf case follows directly. -/
theorem card_characters (t : BinaryTree Unit) :
    (characters t true).card = Nat.fib (2 * t.numLeaves - 1) := total true t

/-- On an edge-rooted drawing `t` with `n` leaf taxa, the convex leaf partitions with each
state occurring at least twice number `F(n − 1)`. The formula includes the one-leaf case,
where there is no such partition and `F(0) = 0`.
Sources: Kelk and Stamoulis (2017), Theorem 3; the one-leaf case follows directly. -/
theorem card_characters_noSingletons (t : BinaryTree Unit) :
    (characters t false).card = Nat.fib (t.numLeaves - 1) := by simpa [width] using total false t

/-- On an edge-rooted drawing of an unrooted binary phylogenetic tree on `n ≥ 2` taxa, for
every `r ≥ 1` the number of convex leaf partitions with `r` states is `choose (2n−r−1) (r−1)`.
Natural subtraction truncates at zero, giving zero outside the feasible range `r ≤ n`.
Sources: M. Steel (1992), *The complexity of reconstructing trees from qualitative characters
and subtrees*; Kelk and Stamoulis (2017), §2, equation (1). -/
theorem card_characters_by_states (t : BinaryTree Unit) (hn : 2 ≤ t.numLeaves) (r : ℕ)
    (hr : 1 ≤ r) : ((characters t true).filter (fun p => p.card = r)).card =
      (2 * t.numLeaves - r - 1).choose (r-1) := byStates true t hn r hr

/-- On an edge-rooted drawing of an unrooted binary phylogenetic tree on `n ≥ 2` taxa, for
`r ≥ 1` the convex leaf partitions with `r` states each occurring on at least two taxa number
`choose (n−r−1) (r−1)`. Natural subtraction truncates at zero.
Sources: Kelk and Stamoulis (2017), Theorem 1. -/
theorem card_characters_noSingletons_by_states (t : BinaryTree Unit) (hn : 2 ≤ t.numLeaves)
    (r : ℕ) (hr : 1 ≤ r) : ((characters t false).filter (fun p => p.card = r)).card =
      (t.numLeaves - r - 1).choose (r-1) := by simpa [width] using byStates false t hn r hr

end Phylogenetics.ConvexCharacter
