/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsEdgeCount
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFramedOnce
import Mathlib.Data.List.Count

/-!
# Use exact endpoint multiplicity to recognize an original RF leaf

Once the raw edge list has been checked for range, loops and duplicates,
the number of occurrences of a vertex in its two endpoint columns equals
its graph degree. The classifier searches normalized words, so it works
regardless of how an input endpoint was written in binary.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

private theorem encodeNatList_frames (xs : List ℕ) :
    bitEncode xs = ((xs.map encodeNat).map delimit).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change delimit (bitEncode x) ++ bitEncode xs =
      delimit (encodeNat x) ++ ((xs.map encodeNat).map delimit).flatten
    rw [BinaryNatEncoding.bitEncode_nat, ih]

/-- **Join the two canonical endpoint columns, preserving both original columns.**

Source: derived here. -/
noncomputable def stackJoinEndpointColumns (k : Fin 4 ↪ K) : Program K Unit :=
  bind (copy (k 1) (k 2) (k 3)) fun _ => copy (k 0) (k 2) (k 3)

/-- **Actual linear runtime and exact combined encoding of all explicit endpoint occurrences.**

Source: derived here. -/
theorem stackJoinEndpointColumns_run (k : Fin 4 ↪ K) (S : Store K) (t : TreeCode)
    (h0 : S (k 0) = bitEncode (t.2.map Prod.fst)) (h1 : S (k 1) = bitEncode (t.2.map Prod.snd))
    (h2 : S (k 2) = []) (h3 : S (k 3) = []) :
    Works (stackJoinEndpointColumns k) (2 * (S (k 1)).length + 2 + (2 * (S (k 0)).length + 2)) S
      (some ((), update S (k 2) (bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd)))) := by
  let T := update S (k 2) (S (k 1))
  let P := copy (k 1) (k 2) (k 3)
  let Q := copy (k 0) (k 2) (k 3)
  have hp : Works P (2 * (S (k 1)).length + 2) S (some ((), T)) := by
    have h := copy_run (k 1) (k 2) (k 3) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) S h3
    simpa only [h2, List.append_nil] using h
  have hT0 : T (k 0) = S (k 0) := update_of_ne (k.injective.ne (by decide : (0 : Fin 4) ≠ 2)) _ _
  have hT2 : T (k 2) = S (k 1) := update_self _ _ _
  have hT3 : T (k 3) = [] :=
    (update_of_ne (k.injective.ne (by decide : (3 : Fin 4) ≠ 2)) _ _).trans h3
  have hq := copy_run (k 0) (k 2) (k 3) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide)) T hT3
  have hEncoding : S (k 0) ++ S (k 1) = bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd) := by
    rw [h0, h1]
    simp only [encodeNatList_frames, List.map_append, List.flatten_append]
  rw [hT0, hT2, hEncoding, show T = update S (k 2) (S (k 1)) from rfl, update_idem] at hq
  exact bind_some (q := fun _ : Unit => Q) hp hq

/-- **The exact-once machine detects a degree-one vertex of the original input graph.**
The verified simple edge list is used without restricting the degrees of other vertices.

Source: derived here. -/
theorem stackLeafDegree_run (k : Fin 7 ↪ K) (S : Store K) (t : TreeCode) (hs : SimpleEdgeList t)
    (u : Fin t.1.length) (h0 : S (k 0) = bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd))
    (h1 : S (k 1) = encodeNat u.val) (he : ∀ i : Fin 7, 2 ≤ i.val → S (k i) = []) :
    Works (stackFramedOnce k) (stackFramedOnceCost (S (k 0)).length (S (k 1)).length) S
      (some (decide ((graph t).degree u = 1), S)) := by
  let ends := t.2.map Prod.fst ++ t.2.map Prod.snd
  let words := ends.map encodeNat
  have h : S (k 0) = (words.map delimit).flatten := by
    rw [h0]
    exact encodeNatList_frames ends
  have hInject : Injective encodeNat := fun _ _ hh => by
    simpa only [decode_encodeNat] using congrArg decodeNat hh
  have hCount : words.count (S (k 1)) = (graph t).degree u := by
    rw [h1, degree_eq_count_explicitEndpoints t hs u]
    exact List.count_map_of_injective ends encodeNat hInject u.val
  have hr := stackFramedOnce_run k S words h he
  simpa only [hCount] using hr

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
