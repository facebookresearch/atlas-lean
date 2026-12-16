/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackProjectedEdgeFrame
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackChunkFold

/-!
# Exact framed layout of the original projected side families

The finite-control folds visit all ordered pairs and emit the frame of a
reversed word exactly for an adjacent pair. Prepending places those frames
in reverse order. This layout preserves the original distance count.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords

-- The word layout produced by the two prepend operations.
def framedReverseWords (words : List (List Bool)) : List Bool :=
  ((reverseEmittedWords words).map delimit).flatten

private theorem framedReverse_append (a b : List (List Bool)) :
    framedReverseWords (a ++ b) = framedReverseWords b ++ framedReverseWords a := by
  unfold framedReverseWords reverseEmittedWords
  rw [List.map_append, List.reverse_append, List.map_append, List.flatten_append]

private theorem framedReverse_cons (a : List Bool) (b : List (List Bool)) :
    framedReverseWords (a :: b) = framedReverseWords b ++ delimit a.reverse := by
  have h := framedReverse_append [a] b
  change framedReverseWords (a :: b) = framedReverseWords b ++ (delimit a.reverse ++ []) at h
  simpa only [List.append_nil] using h

private theorem framedReverse_flatMap {α : Type} (xs : List α) (f : α → List (List Bool)) :
    framedReverseWords (xs.flatMap f) = xs.reverse.flatMap (fun x => framedReverseWords (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, framedReverse_append, ih, List.reverse_cons, List.flatMap_append]
    simp

private theorem framedReverse_filterMap {α : Type} (xs : List α) (f : α → Option (List Bool)) :
    framedReverseWords (xs.filterMap f) = xs.reverse.flatMap (fun x =>
      match f x with
      | none => []
      | some w => delimit w.reverse) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, List.flatMap_append]
    cases h : f x with
    | none => simp [ih, h]
    | some w => simp [framedReverse_cons, ih, h]

/-- **The precise bitstring emitted by the two physical loops over ordered vertex pairs.**

Source: derived here. -/
def projectedFrameList (t : TreeCode) {s : TreeCode} (a : TreeAudit s)
    (place : Leaf t → Fin s.1.length) : List Bool :=
  (List.finRange s.1.length).reverse.flatMap (squareOuterChunk (edgeProjectionFrame t a place))

/-- **The projected loop layout is the exact framed reversal of the original projected words.**

Source: derived here. -/
theorem projectedFrameList_eq (t : TreeCode) {s : TreeCode} (a : TreeAudit s)
    (place : Leaf t → Fin s.1.length) :
    projectedFrameList t a place = framedReverseWords (projectedWords t a place) := by
  unfold projectedFrameList projectedWords squareOuterChunk
  rw [framedReverse_flatMap]
  congr 1
  funext u
  rw [framedReverse_filterMap]
  congr 1
  funext v
  by_cases h : (graph s).Adj u v <;> simp [edgeProjectionFrame, edgeProjectionWord, h]

private theorem flatMap_length_le {α : Type} (xs : List α) (f : α → List Bool) (B : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : (f x).length ≤ B := h x List.mem_cons_self
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **The emitted projected-word table is polynomially bounded by the two vertex counts.**

Source: derived here. -/
theorem projectedFrameList_length_le (t : TreeCode) {s : TreeCode} (a : TreeAudit s)
    (place : Leaf t → Fin s.1.length) :
    (projectedFrameList t a place).length ≤ s.1.length * (s.1.length * (2 * t.1.length + 1)) := by
  let V := (List.finRange s.1.length).reverse
  have hV : V.length = s.1.length := by simp only [V, List.length_reverse, List.length_finRange]
  have hl : (leafVertices t).length ≤ t.1.length :=
    (List.length_filterMap_le _ _).trans_eq List.length_finRange
  have hChunk (u v : Fin s.1.length) :
      (edgeProjectionFrame t a place u v).length ≤ 2 * t.1.length + 1 := by
    unfold edgeProjectionFrame
    by_cases h : (graph s).Adj u v
    · rw [ite_eq_left h, length_delimit, edgeProjectionWord, List.length_reverse, List.length_map]
      omega
    · simp only [ite_eq_right h, List.length_nil, Nat.zero_le]
  have hInner (u : Fin s.1.length) :
      (squareOuterChunk (edgeProjectionFrame t a place) u).length ≤
        s.1.length * (2 * t.1.length + 1) := by
    have h := flatMap_length_le V (edgeProjectionFrame t a place u) _ (fun v _ => hChunk u v)
    rwa [hV] at h
  have h := flatMap_length_le V (squareOuterChunk (edgeProjectionFrame t a place)) _
    (fun u _ => hInner u)
  rwa [hV] at h

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
