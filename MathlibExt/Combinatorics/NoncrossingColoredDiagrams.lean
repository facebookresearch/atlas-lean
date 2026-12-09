/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Circular.ZMod
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Noncrossing colored diagrams, trees and dissections

Blocks and the slots within each block carry their natural cyclic orders. Vertex labels and
color names are separate: an isomorphism of colored trees fixes the colors, and a rotation
of a polygon carries its marked face without permuting its colors.

Source: Bethany Marsh and Sibylle Schroll, *A circular order on edge-coloured trees and RNA
m-diagrams*, Adv. in Appl. Math. 54 (2014), 11–26,
[doi:10.1016/j.aam.2013.09.009](https://doi.org/10.1016/j.aam.2013.09.009);
[arXiv:1010.3763](https://arxiv.org/abs/1010.3763), §§2–4.
-/

@[expose] public section

namespace NoncrossingColoredDiagrams

/-- **Crossing chords.** The chords `ab` and `cd` cross if `c` is strictly between `a` and
`b` in cyclic order and `d` strictly between `b` and `a`, or conversely with `c,d` exchanged.
Source: Marsh and Schroll, §3 (noncrossing diagrams). -/
def ChordsCross {n : ℕ} (a b c d : Fin n) : Prop :=
  (sbtw a c b ∧ sbtw b d a) ∨ (sbtw a d b ∧ sbtw b c a)

/-- **Color matchings.** Each of `m` colors acts by an involution on `k` vertices. A
transposition pairs its endpoints; a fixed point is an unused slot. The actions of distinct
colors need not be distinct. Source: encoding of Marsh and Schroll, §§2–3. -/
@[ext] structure ColorMatchings (k m : ℕ) where
  act : Fin m → Equiv.Perm (Fin k)
  involutive : ∀ c, Function.Involutive (act c)

/-- **Underlying simple graph.** Distinct vertices `x,y` are adjacent exactly when some
color sends `x` to `y`. Source: encoding of Marsh and Schroll, §§2–3. -/
def ColorMatchings.graph {k m : ℕ} (M : ColorMatchings k m) : SimpleGraph (Fin k) where
  Adj x y := x ≠ y ∧ ∃ c, M.act c x = y
  symm := ⟨by
    rintro x y ⟨h, c, rfl⟩
    exact ⟨h.symm, c, M.involutive c x⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Boundary slot.** Color `c < m` in block `x < k` has index `x * m + c` among the
`k * m` slots, starting at zero. Source: indexing convention for Marsh and Schroll, §3. -/
def slot {k m : ℕ} (x : Fin k) (c : Fin m) : Fin (k * m) :=
  ⟨x.val * m + c.val, by
    calc
      x.val * m + c.val < x.val * m + m := Nat.add_lt_add_left c.isLt _
      _ = (x.val + 1) * m := (Nat.succ_mul _ _).symm
      _ ≤ k * m := Nat.mul_le_mul_right _ x.isLt⟩

/-- **Connected noncrossing diagram.** The matchings on `k` blocks with `m` slots per block
have connected underlying graph. No two occupied slots give crossing chords between their
respective same-color partner slots. Source: Marsh and Schroll, §3. -/
@[ext] structure Diagram (k m : ℕ) extends ColorMatchings k m where
  connected : toColorMatchings.graph.Connected
  noncrossing : ∀ c d x y, act c x ≠ x → act d y ≠ y →
    ¬ ChordsCross (slot x c) (slot (act c x) c) (slot y d) (slot (act d y) d)

/-- **Labeled colored tree.** A family of `m` matchings on `Fin k` whose graph is a tree;
if two colors send a vertex to the same *different* vertex, they coincide. Each color thus
occurs at most once at a vertex and an edge has only one color. Source: Marsh and Schroll, §2. -/
@[ext] structure ColoredTree (k m : ℕ) extends ColorMatchings k m where
  tree : toColorMatchings.graph.IsTree
  separate : ∀ c d x, act c x ≠ x → act c x = act d x → c = d

instance {k m : ℕ} : Finite (ColorMatchings k m) :=
  Finite.of_injective ColorMatchings.act fun _ _ => ColorMatchings.ext

instance {k m : ℕ} : Finite (Diagram k m) :=
  Finite.of_injective (fun T : Diagram k m => T.act) fun _ _ => Diagram.ext

instance {k m : ℕ} : Finite (ColoredTree k m) :=
  Finite.of_injective (fun T : ColoredTree k m => T.act) fun _ _ => ColoredTree.ext

/-- **Circular order.** Compose the color involutions of the tree, applying color `0` first
and `m − 1` last (the empty composition is the identity). Source: Marsh and Schroll, §2. -/
def ColoredTree.circularOrder {k m : ℕ} (T : ColoredTree k m) : Equiv.Perm (Fin k) :=
  (List.finRange m).foldl (fun p c => p.trans (T.act c)) (Equiv.refl _)

/-- **Descending trees.** Labeled colored trees whose circular order is the inverse of the
cyclic successor `finRotate k`, including the identity for `k = 1`.
Source: Marsh and Schroll, Theorem 3.1. -/
abbrev DescendingTree (k m : ℕ) :=
  {T : ColoredTree k m // T.circularOrder = (finRotate k).symm}

/-- **Color-preserving relabeling.** A permutation `p` intertwines trees `T,U` if
`p (T.act c x) = U.act c (p x)` for every color and vertex, fixed slots included.
Source: Marsh and Schroll, §§2–3. -/
def ColoredTree.Respects {k m : ℕ} (T U : ColoredTree k m) (p : Equiv.Perm (Fin k)) : Prop :=
  ∀ c x, p (T.act c x) = U.act c (p x)

/-- **Vertex-rooted colored trees.** Pairs of a labeled tree and a root vertex, modulo
color-preserving vertex permutations that carry the first root to the second.
Source: Marsh and Schroll, Remark 3.3. -/
def RootedTree (k m : ℕ) := Quot fun A B : ColoredTree k m × Fin k =>
  ∃ p : Equiv.Perm (Fin k), A.1.Respects B.1 p ∧ p A.2 = B.2

/-- **Side colors.** A partial assignment of `m` colors to unordered pairs of the `n`
polygon vertices. `none` denotes an absent segment; no dissection conditions are imposed here.
Source: encoding of Marsh and Schroll, §3. -/
abbrev SideColors (n m : ℕ) := Sym2 (Fin n) → Option (Fin m)

/-- **Face vertex set.** `F` is inclusion-maximal among sets for which no segment joining
two members crosses a segment assigned a color by `s`. Source: encoding of the faces in
Marsh and Schroll, §3. -/
def IsFace {n m : ℕ} (s : SideColors n m) (F : Finset (Fin n)) : Prop :=
  Maximal (fun A : Finset (Fin n) => ∀ a ∈ A, ∀ b ∈ A, ∀ c d,
    (s s(c, d)).isSome → ¬ ChordsCross a b c d) F

/-- **Clockwise face coloring.** `F` is exactly the image of an injective `m`-term list
of vertices. Every increasing triple occurs in strict cyclic order, and the side from
vertex `i` to its cyclic successor has color `i`. Source: Marsh and Schroll, §3. -/
def FaceColors {n m : ℕ} (s : SideColors n m) (F : Finset (Fin n)) : Prop :=
  ∃ v : Fin m → Fin n, Function.Injective v ∧ (∀ x, x ∈ F ↔ ∃ i, v i = x) ∧
    (∀ i j l, i < j → j < l → sbtw (v i) (v j) (v l)) ∧
    ∀ i, s s(v i, v (finRotate m i)) = some i

/-- **Polygon size.** The boundary size parameter is `(m − 2) * k + 2`, with subtraction
in the natural numbers. Source: Marsh and Schroll, §3. -/
abbrev polygonSize (k m : ℕ) := (m - 2) * k + 2

/-- **Face-rooted labeled dissection.** On the polygon of size `(m − 2) * k + 2`, no loop
is present, every boundary side is present, and no present segments cross. There are exactly
`k` faces; all satisfy `FaceColors` and the chosen root is one of them.
Source: Marsh and Schroll, §3. -/
structure RootedDissection (k m : ℕ) where
  side : SideColors (polygonSize k m) m
  noLoops : ∀ a, side s(a, a) = none
  boundary : ∀ a, (side s(a, finRotate _ a)).isSome
  noncrossing : ∀ a b c d, (side s(a, b)).isSome → (side s(c, d)).isSome →
    ¬ ChordsCross a b c d
  faceCount : Nat.card {F // IsFace side F} = k
  coloring : ∀ F, IsFace side F → FaceColors side F
  root : Finset (Fin (polygonSize k m))
  rootFace : IsFace side root

/-- **Rotation of rooted dissections.** A single cyclic shift by `t` transports every
unordered pair's optional color from `A` to `B` and carries membership in `A.root` to
membership in `B.root`. Source: Marsh and Schroll, §3. -/
def RootedDissection.IsRotation {k m : ℕ} (A B : RootedDissection k m) : Prop :=
  ∃ t : Fin (polygonSize k m), (∀ a b,
    B.side s(finCycle t a, finCycle t b) = A.side s(a, b)) ∧
    ∀ a, finCycle t a ∈ B.root ↔ a ∈ A.root

/-- **Rooted angulations up to rotation.** The quotient of face-rooted colored dissections
by cyclic shifts preserving all side colors and the root. Source: Marsh and Schroll, §3. -/
def RootedAngulation (k m : ℕ) := Quot (@RootedDissection.IsRotation k m)

/-- **Two-color component.** `x` is reachable from `a` by zero or more applications of
color `i` or `j`. For a colored tree and distinct colors this selects the whole maximal
alternating chain. Source: encoding of Marsh and Schroll, Definition 4.1. -/
def ColorMatchings.OnChain {k m : ℕ} (T : ColorMatchings k m) (i j : Fin m) (a x : Fin k) : Prop :=
  Relation.ReflTransGen (fun u v => T.act i u = v ∨ T.act j u = v) a x

/-- **Direction of induction.** Right selects the second color's involution and left the
first when relabeling chain edges. Source: Marsh and Schroll, Definition 4.1. -/
inductive Turn where
  | right
  | left
  deriving DecidableEq

/-- **One whole-chain move on color matchings.** Let `p` be the action of `j` for a right turn,
of `i` for a left turn. On the `i,j` component of `a`, the new actions of `i,j` are respectively
`p ∘ T.act j ∘ p` and `p ∘ T.act i ∘ p`. All other colors there and every entry outside the
component stay unchanged. When `i = j`, the move is the identity: conjugating an involution by
itself leaves it unchanged.

Source: Marsh and Schroll, Definition 4.1, treats labeled colored trees with `i < j`.
The relation on arbitrary color matchings without an ordering hypothesis is defined here. -/
def ColorMatchings.TurnsTo {k m : ℕ} (T U : ColorMatchings k m) (dir : Turn) (i j : Fin m)
    (a : Fin k) : Prop := by
  classical
  let p := T.act (match dir with | .right => j | .left => i)
  exact ∀ c x, U.act c x = if T.OnChain i j a x then
    (if c = i then p (T.act j (p x)) else if c = j then p (T.act i (p x)) else T.act c x)
    else T.act c x

/-- **Adjacent-color step.** A single left or right turn at some vertex with colors `i,j`
such that `j.val = i.val + 1`; the colors do not wrap around.
Source: Marsh and Schroll, Definition 4.4. -/
def ColoredTree.Step {k m : ℕ} (T U : ColoredTree k m) : Prop :=
  ∃ (dir : Turn) (i j : Fin m) (a : Fin k), j.val = i.val + 1 ∧
    T.toColorMatchings.TurnsTo U.toColorMatchings dir i j a

/-- **Induction equivalence.** The reflexive transitive closure of adjacent-color steps on
labeled colored trees: zero or more directed steps. Source: Marsh and Schroll, Definition 4.4. -/
abbrev ColoredTree.InductionEquivalent {k m : ℕ} := Relation.ReflTransGen (@ColoredTree.Step k m)

end NoncrossingColoredDiagrams
