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
public import Mathlib.SetTheory.Cardinal.Finite
import Batteries.Util.ProofWanted

/-!
# Noncrossing coloured diagrams and edge-coloured trees

The objects below use a fixed clockwise order both on the blocks of a diagram and on the
colours within each block. Polygon rotations preserve orientation and carry the root face
and its colours with them; they do not rename the colours.

Source: Robert J. Marsh and Sibylle Schroll, *A circular order on edge-coloured trees and
RNA m-diagrams*, §§2–4, [arXiv:1010.3763](https://arxiv.org/abs/1010.3763).
-/

@[expose] public section

namespace NoncrossingColouredDiagramsWanted

/-- A triple of distinct points occurs in the indicated clockwise order in a cyclically
ordered initial segment of the natural numbers. -/
def clockwise {n : ℕ} (a b c : Fin n) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

/-- Two chords cross in their interiors if their four distinct endpoints alternate.
Both orientations of each chord give the same predicate. -/
def chordsCross {n : ℕ} (a b c d : Fin n) : Prop :=
  (clockwise a c b ∧ clockwise b d a) ∨ (clockwise a d b ∧ clockwise b c a)

/-- Each colour acts as an involution: a transposed pair is an edge, a fixed point an
unused slot. Different colours need not act by different involutions. -/
@[ext] structure ColourMatchings (k m : ℕ) where
  act : Fin m → Equiv.Perm (Fin k)
  involutive : ∀ c, Function.Involutive (act c)

/-- The simple graph obtained by forgetting the colours and ignoring the unused slots. -/
def ColourMatchings.graph {k m : ℕ} (M : ColourMatchings k m) : SimpleGraph (Fin k) where
  Adj x y := x ≠ y ∧ ∃ c, M.act c x = y
  symm := ⟨by
    rintro x y ⟨h, c, rfl⟩
    exact ⟨h.symm, c, M.involutive c x⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The boundary index of the slot of colour `c` at block `x` (blocks first). -/
def slot {k m : ℕ} (x : Fin k) (c : Fin m) : Fin (k * m) :=
  ⟨x.val * m + c.val, by
    calc
      x.val * m + c.val < x.val * m + m := Nat.add_lt_add_left c.isLt _
      _ = (x.val + 1) * m := (Nat.succ_mul _ _).symm
      _ ≤ k * m := Nat.mul_le_mul_right _ x.isLt⟩

/-- A connected noncrossing diagram. The arc of an occupied slot runs to the slot of the
same colour at its partner block. Crossings are checked on slots, not just blocks. -/
@[ext] structure Diagram (k m : ℕ) extends ColourMatchings k m where
  connected : toColourMatchings.graph.Connected
  noncrossing : ∀ c d x y, act c x ≠ x → act d y ≠ y →
    ¬ chordsCross (slot x c) (slot (act c x) c) (slot y d) (slot (act d y) d)

/-- A labelled tree on `Fin k` with a proper edge colouring by `Fin m`.
The separation condition excludes parallel edges of different colours. -/
@[ext] structure ColouredTree (k m : ℕ) extends ColourMatchings k m where
  tree : toColourMatchings.graph.IsTree
  separate : ∀ c d x, act c x ≠ x → act c x = act d x → c = d

instance {k m : ℕ} : Finite (ColourMatchings k m) :=
  Finite.of_injective ColourMatchings.act fun _ _ => ColourMatchings.ext

instance {k m : ℕ} : Finite (Diagram k m) :=
  Finite.of_injective (fun T : Diagram k m => T.act) fun _ _ => Diagram.ext

instance {k m : ℕ} : Finite (ColouredTree k m) :=
  Finite.of_injective (fun T : ColouredTree k m => T.act) fun _ _ => ColouredTree.ext

/-- Apply the colour involutions in increasing order, starting with colour zero. -/
def ColouredTree.circularOrder {k m : ℕ} (T : ColouredTree k m) : Equiv.Perm (Fin k) :=
  (List.finRange m).foldl (fun p c => p.trans (T.act c)) (Equiv.refl _)

/-- Labelled trees with the fixed descending circular order, including the identity on
one vertex. -/
abbrev DescendingTree (k m : ℕ) :=
  {T : ColouredTree k m // T.circularOrder = (finRotate k).symm}

/-- A relabelling of vertices intertwines each individual colour, including its fixed slots. -/
def ColouredTree.Respects {k m : ℕ} (T U : ColouredTree k m) (p : Equiv.Perm (Fin k)) : Prop :=
  ∀ c x, p (T.act c x) = U.act c (p x)

/-- Vertex-rooted trees up to colour- and root-preserving relabelling. -/
def RootedTree (k m : ℕ) := Quot fun A B : ColouredTree k m × Fin k =>
  ∃ p : Equiv.Perm (Fin k), A.1.Respects B.1 p ∧ p A.2 = B.2

/-- The actual sides of a dissection form a partial colouring of unordered vertex pairs:
`none` means the segment is not present. This includes exterior sides and chosen diagonals. -/
abbrev SideColours (n m : ℕ) := Sym2 (Fin n) → Option (Fin m)

/-- A face of a noncrossing dissection is a maximal set of pairwise cofacial vertices.
Two vertices are cofacial precisely when their segment crosses no side of the dissection. -/
def IsFace {n m : ℕ} (s : SideColours n m) (F : Finset (Fin n)) : Prop :=
  Maximal (fun A : Finset (Fin n) => ∀ a ∈ A, ∀ b ∈ A, ∀ c d,
    (s s(c, d)).isSome → ¬ chordsCross a b c d) F

/-- A clockwise listing of the vertices of one face, starting with the side of colour zero.
The final side returns to the first vertex. -/
def FaceColours {n m : ℕ} (s : SideColours n m) (F : Finset (Fin n)) : Prop :=
  ∃ v : Fin m → Fin n, Function.Injective v ∧ (∀ x, x ∈ F ↔ ∃ i, v i = x) ∧
    (∀ i j l, i < j → j < l → clockwise (v i) (v j) (v l)) ∧
    ∀ i, s s(v i, v (finRotate m i)) = some i

/-- Number of vertices of the polygon cut into `k` faces of size `m`. -/
abbrev polygonSize (k m : ℕ) := (m - 2) * k + 2

/-- A rooted, side-coloured angulation of a polygon with numbered boundary vertices.
The face predicate is determined by the actual chords, not by a supplied incidence graph. -/
structure RootedDissection (k m : ℕ) where
  side : SideColours (polygonSize k m) m
  noLoops : ∀ a, side s(a, a) = none
  boundary : ∀ a, (side s(a, finRotate _ a)).isSome
  noncrossing : ∀ a b c d, (side s(a, b)).isSome → (side s(c, d)).isSome →
    ¬ chordsCross a b c d
  faceCount : Nat.card {F // IsFace side F} = k
  colouring : ∀ F, IsFace side F → FaceColours side F
  root : Finset (Fin (polygonSize k m))
  rootFace : IsFace side root

/-- One global cyclic shift must carry both every coloured side and the marked face.
A reflection, a change of root alone, or a permutation of colour names is not a rotation. -/
def RootedDissection.IsRotation {k m : ℕ} (A B : RootedDissection k m) : Prop :=
  ∃ t : Fin (polygonSize k m), (∀ a b,
    B.side s(finCycle t a, finCycle t b) = A.side s(a, b)) ∧
    ∀ a, finCycle t a ∈ B.root ↔ a ∈ A.root

/-- Rooted, coloured angulations modulo rotations of the ambient polygon. -/
def RootedAngulation (k m : ℕ) := Quot (@RootedDissection.IsRotation k m)

/-- The maximal two-colour chain through `a` is the whole connected component for the
selected colours. In a properly coloured tree this is an alternating path, possibly a vertex. -/
def ColouredTree.OnChain {k m : ℕ} (T : ColouredTree k m) (i j : Fin m) (a x : Fin k) : Prop :=
  Relation.ReflTransGen (fun u v => T.act i u = v ∨ T.act j u = v) a x

/-- Right interchanges endpoint labels on the higher colour; left on the lower colour. -/
inductive Turn where
  | right
  | left
  deriving DecidableEq

/-- A single induction on the maximal `i,j`-chain through `a`. On the chain the two colours
exchange names and each edge has its endpoints relabelled by the chosen involution.
Every off-chain incidence keeps its old vertex label; in particular branches are not migrated
by a relabelling of the whole tree. This relation specifies all entries of the result. -/
def ColouredTree.TurnsTo {k m : ℕ} (T U : ColouredTree k m) (dir : Turn) (i j : Fin m)
    (a : Fin k) : Prop := by
  classical
  let p := T.act (match dir with | .right => j | .left => i)
  exact ∀ c x, U.act c x = if T.OnChain i j a x then
    (if c = i then p (T.act j (p x)) else if c = j then p (T.act i (p x)) else T.act c x)
    else T.act c x

/-- Generators use only consecutive colours in the linear order (no wraparound). -/
def ColouredTree.Step {k m : ℕ} (T U : ColouredTree k m) : Prop :=
  ∃ (dir : Turn) (i j : Fin m) (a : Fin k), j.val = i.val + 1 ∧ T.TurnsTo U dir i j a

/-- Two labelled trees are induction equivalent when a finite, possibly empty, sequence of
adjacent-colour moves carries the first to the second. -/
abbrev ColouredTree.InductionEquivalent {k m : ℕ} :=
  Relation.ReflTransGen (@ColouredTree.Step k m)

/-- The correspondence, enumeration and induction-class classification of Marsh and Schroll.
Each fixed-order class has the diagram count; the unrestricted labelled count includes all
circular orders. The division-free identities express the two exact integer formulas.
The induction on a chosen chain exists uniquely and the opposite turn reverses it there.
Every unlabelled coloured shape is represented in each induction class. -/
theorem_wanted enumeration_and_induction_classes (k m : ℕ) (hk : 1 ≤ k) (hm : 3 ≤ m) :
    (Nonempty (Diagram k m ≃ RootedTree k m) ∧
      Nonempty (RootedTree k m ≃ DescendingTree k m) ∧
      Nonempty (DescendingTree k m ≃ RootedAngulation k m)) ∧
    polygonSize k m * Nat.card (Diagram k m) = m * Nat.choose ((m - 1) * k) (k - 1) ∧
    (polygonSize k m).factorial * Nat.card (ColouredTree k m) = m * ((m - 1) * k).factorial ∧
    (∀ (T : ColouredTree k m) (x y : Fin k), ∃ t : ℕ, (T.circularOrder ^ t) x = y) ∧
    (∀ (T : ColouredTree k m) (i j : Fin m) (a : Fin k), i < j →
      (∀ dir, ∃! U, T.TurnsTo U dir i j a) ∧
      (∀ U, T.TurnsTo U .right i j a ↔ U.TurnsTo T .left i j a)) ∧
    (∀ T U : ColouredTree k m, T.InductionEquivalent U ↔ T.circularOrder = U.circularOrder) ∧
    ∀ T S : ColouredTree k m, ∃ U, T.InductionEquivalent U ∧ ∃ p, U.Respects S p

end NoncrossingColouredDiagramsWanted
