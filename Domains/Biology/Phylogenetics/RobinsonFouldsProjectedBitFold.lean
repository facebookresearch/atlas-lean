/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsSideWords
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackOutputFold

/-!
# Reversed RF projected words preserve disagreement

The machine prepends bits within a projected word and prepends framed words
within its list. Reversing these orders does not affect the count. The
projected bit list uses the same source leaf order for both trees.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **List ordering does not affect the count of distinct missing words.**

Source: derived here. -/
theorem missingWords_reverse_lists (other words : List (List Bool)) :
    missingWords other.reverse words.reverse = missingWords other words := by
  have hw : words.reverse.toFinset = words.toFinset := by ext w; simp
  have ho : other.reverse.toFinset = other.toFinset := by ext w; simp
  rw [missingWords_eq_sdiff_card, missingWords_eq_sdiff_card, hw, ho]

/-- **An injective recoding of both lists preserves their disagreement count.**

Source: derived here. -/
theorem missingWords_map_injective (f : List Bool → List Bool) (hf : Injective f)
    (other words : List (List Bool)) :
    missingWords (other.map f) (words.map f) = missingWords other words := by
  have hmem (w : List Bool) (xs : List (List Bool)) : f w ∈ xs.map f ↔ w ∈ xs := by
    constructor
    · intro h
      obtain ⟨a, ha, he⟩ := List.mem_map.mp h
      exact (hf he) ▸ ha
    · intro h
      exact List.mem_map.mpr ⟨w, h, rfl⟩
  induction words with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, missingWords, hmem, ih]

/-- **Reverse both the word bits and the list order, as in the prepend emitter.**

Source: derived here. -/
def reverseEmittedWords (words : List (List Bool)) : List (List Bool) :=
  (words.map List.reverse).reverse

/-- **Both reversals preserve the exact one-sided disagreement.**

Source: derived here. -/
theorem missingWords_reverseEmitted (other words : List (List Bool)) :
    missingWords (reverseEmittedWords other) (reverseEmittedWords words) =
      missingWords other words := by
  unfold reverseEmittedWords
  rw [missingWords_reverse_lists, missingWords_map_injective List.reverse
    (Function.Involutive.injective List.reverse_reverse)]

/-- **One optional bit at each of the source vertices.** It contributes only for a degree-one
leaf, whose location is specified by the original left or right embedding.

Source: derived here. -/
def projectedVertexBit (t : TreeCode) {s : TreeCode} (a : TreeAudit s)
    (place : Leaf t → Fin s.1.length) (e : Fin s.1.length × Fin s.1.length)
    (i : Fin t.1.length) : Option Bool :=
  if h : (graph t).degree i = 1 then some (a.mask e (place ⟨i, h⟩)) else none

/-- **Filtering the original vertices produces exactly the source-ordered projected side word.**

Source: derived here. -/
theorem projectedVertexBits_eq (t : TreeCode) {s : TreeCode} (a : TreeAudit s)
    (place : Leaf t → Fin s.1.length) (e : Fin s.1.length × Fin s.1.length) :
    (List.finRange t.1.length).filterMap (projectedVertexBit t a place e) =
      (leafVertices t).map (fun l => a.mask e (place l)) := by
  rw [leafVertices, List.map_filterMap]
  congr 1
  funext i
  by_cases h : (graph t).degree i = 1
  · simp only [projectedVertexBit, dite_eq_left h, Option.map_some]
  · simp only [projectedVertexBit, dite_eq_right h, Option.map_none]

-- The frame stack accumulates the reversed optional bits of the visited prefix.
def projectedBitPrefix {n : ℕ} (bits : Fin n → Option Bool) (i : ℕ) : List Bool :=
  (((List.finRange n).take i).filterMap bits).reverse

private theorem projectedBitPrefix_succ {n : ℕ} (bits : Fin n → Option Bool) (i : Fin n) :
    projectedBitPrefix bits (i.val + 1) = (bits i).toList ++ projectedBitPrefix bits i.val := by
  have hi : i.val < (List.finRange n).length := by
    simpa only [List.length_finRange] using i.isLt
  have hGet : (List.finRange n)[i.val] = i := by
    rw [List.getElem_finRange]
    exact Fin.ext rfl
  unfold projectedBitPrefix
  rw [List.take_succ_eq_append_getElem hi, List.filterMap_append, List.reverse_append, hGet]
  cases h : bits i <;> simp [h]

/-- **Actual preserving fold of optional projected bits.** The supplied row machine must
exhibit its real time bound and emit exactly the designated (possibly absent) bit at each
physical source index. The verified fold emits the exact reversed projection.

Source: derived here. -/
theorem foldProjectedBits_run (k : Fin 6 ↪ K) (row : Program K Unit) (S : Store K)
    (n perRow : ℕ) (bits : Fin n → Option Bool) (h0 : (S (k 0)).length = n)
    (he : ∀ i : Fin 6, 1 ≤ i.val → i.val ≤ 4 → S (k i) = [])
    (hRows : ∀ i : Fin n,
      let T := outputFoldStore k S i.val (projectedBitPrefix bits i.val ++ S (k 5))
      Works row perRow T (some ((), match bits i with
        | none => T
        | some bit => update T (k 5) (bit :: T (k 5))))) :
    Works (foldKeepingFuel k row) (outputFoldCost n perRow) S
      (some ((), update S (k 5)
        (((List.finRange n).filterMap bits).reverse ++ S (k 5)))) := by
  let word (i : ℕ) := projectedBitPrefix bits i ++ S (k 5)
  have hBase : word 0 = S (k 5) := rfl
  have hRow (i : ℕ) (hi : i < n) : Works row perRow (outputFoldStore k S i (word i))
      (some ((), update (outputFoldStore k S i (word i)) (k 5) (word (i + 1)))) := by
    let v : Fin n := ⟨i, hi⟩
    let T := outputFoldStore k S i (word i)
    have h := hRows v
    change Works row perRow T (some ((), match bits v with
      | none => T
      | some bit => update T (k 5) (bit :: T (k 5)))) at h
    have heq : T (k 5) = word i := update_self _ _ _
    have hn : word (i + 1) = (bits v).toList ++ word i := by
      change projectedBitPrefix bits (v.val + 1) ++ S (k 5) = (bits v).toList ++ word i
      rw [projectedBitPrefix_succ bits v, List.append_assoc]
    change Works row perRow T (some ((), update T (k 5) (word (i + 1))))
    cases hb : bits v with
    | none =>
      rw [hb] at h hn
      simp only [Option.toList_none, List.nil_append] at hn
      rw [hn, ← heq, update_eq_self]
      exact h
    | some bit =>
      rw [hb] at h hn
      simp only [Option.toList_some, List.cons_append, List.nil_append] at hn
      rw [hn]
      rwa [heq] at h
  have h := foldKeepingFuel_run k row S n perRow word h0 he hBase hRow
  have hFinal : word n = ((List.finRange n).filterMap bits).reverse ++ S (k 5) := by
    unfold word projectedBitPrefix
    rw [List.take_of_length_le (by rw [List.length_finRange])]
  rwa [hFinal] at h

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
