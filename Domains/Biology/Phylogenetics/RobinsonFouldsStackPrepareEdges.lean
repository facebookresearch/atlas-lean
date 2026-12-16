/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackExactPairColumns
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackSimpleEdges
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackLeafDegree
import Mathlib.Tactic.GCongr

/-!
# Prepare the original RF edge tables from their raw encoding

Decode and normalize the pair list, keep a copy of the canonical endpoint
occurrences for degree tests, then check the complete simple edge predicate.
The verified undirected key table is available for the graph queries.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- The parser leaves the two canonical columns on 6 and 7, with raw input on 27.
def rfEdgeParserSlot : ListNatPair.K → Fin 29
  | .input => 27
  | .acc false => 0
  | .acc true => 1
  | .output false => 6
  | .output true => 7
  | .pair (.pair .input) => 8
  | .pair (.pair .left) => 9
  | .pair (.pair .scratch) => 10
  | .pair .buffer => 11
  | .pair .left => 12
  | .pair .right => 13

def rfEdgeParserSlots : ListNatPair.K ↪ Fin 29 := ⟨rfEdgeParserSlot, by decide⟩

-- Join the canonical columns on 28 before the simple-edge checker consumes them.
def rfEdgeJoinSlots : Fin 4 ↪ Fin 29 := ⟨![6, 7, 28, 16], by decide⟩

-- The simple-edge checker uses the first twenty-seven stacks.
def rfEdgeCheckerSlots (k : Fin 29 ↪ K) : Fin 27 ↪ K where
  toFun i := k (Fin.castLE (by decide : 27 ≤ 29) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 29 => j.val) (k.injective h))

/-- **Prepare the exact endpoint and undirected key tables, checking the raw edge list.**
The supplied canonical vertex count is on 19. The outputs are 28 and 2.

Source: derived here. -/
noncomputable def stackPrepareEdges (k : Fin 29 ↪ K) : Program K Unit :=
  bind (projectNatPairs (rfEdgeParserSlots.trans k)) fun _ =>
    bind (stackJoinEndpointColumns (rfEdgeJoinSlots.trans k)) fun _ =>
      stackSimpleEdges (rfEdgeCheckerSlots k)

-- The checked parser consumes the raw list and fills the two output tables.
def preparedEdgesStore (k : Fin 29 ↪ K) (S : Store K) (es : List (ℕ × ℕ)) : Store K :=
  update (setTwo S (k 27) (k 28) [] (bitEncode (es.map Prod.fst ++ es.map Prod.snd)))
    (k 2) (bitEncode (es.map undirectedEdgeKey))

/-- **The uniform polynomial time for preparing an original graph's edge tables.**

Source: derived here. -/
def prepareEdgesCost (L N : ℕ) : ℕ :=
  16 * L + 3 + (8 * L + 4 + simpleEdgeScanCost (4 * L + N))

/-- **The canonical endpoint table and key table are both bounded by the raw input length.**

Source: derived here. -/
theorem preparedEdges_length {raw : List Bool} {es : List (ℕ × ℕ)}
    (h : bitDecode raw = some es) :
    (bitEncode (es.map Prod.fst ++ es.map Prod.snd)).length ≤ 4 * raw.length ∧
      (bitEncode (es.map undirectedEdgeKey)).length ≤ 8 * raw.length := by
  have hLen := ListNatPair.projection_length_le h
  constructor
  · simpa only [bitEncode_nat_list_eq_frames, List.map_append, List.flatten_append,
      List.length_append] using hLen
  · have hn := edgeKeyList_length_le es
    omega

open Classical in
/-- **Actual bounded original edge preparation, on all raw edge-list words.** The successful
postcondition uses exactly the original decoder and `SimpleEdgeList` predicate.

Source: derived here. -/
theorem stackPrepareEdges_run (k : Fin 29 ↪ K) (S : Store K) (labels : List ℕ)
    (hn : S (k 19) = encodeNat labels.length)
    (he : ∀ i : Fin 29, i ≠ 19 → i ≠ 27 → S (k i) = []) :
    Works (stackPrepareEdges k) (prepareEdgesCost (S (k 27)).length (S (k 19)).length) S
      ((bitDecode (α := List (ℕ × ℕ)) (S (k 27))).bind fun es =>
        if SimpleEdgeList (labels, es) then some ((), preparedEdgesStore k S es) else none) := by
  let L := (S (k 27)).length
  let N := (S (k 19)).length
  let ka := rfEdgeParserSlots.trans k
  let kb := rfEdgeJoinSlots.trans k
  let kc := rfEdgeCheckerSlots k
  let P := projectNatPairs ka
  let Q := stackJoinEndpointColumns kb
  let R := stackSimpleEdges kc
  let tail (_ : Unit) := bind Q (fun _ => R)
  have hSlot : ∀ i : ListNatPair.K, i ≠ .input → rfEdgeParserSlots i ≠ 19 ∧
      rfEdgeParserSlots i ≠ 27 := by decide
  have hp := projectNatPairs_exact_run ka S (fun i hi => he _ (hSlot i hi).1 (hSlot i hi).2)
  change Works P (16 * L + 3) S
    ((bitDecode (α := List (ℕ × ℕ)) (S (k 27))).map fun es =>
      ((), parsedPairColumnStore ka S es)) at hp
  change Works (bind P tail) (prepareEdgesCost L N) S _
  cases hd : bitDecode (α := List (ℕ × ℕ)) (S (k 27)) with
  | none =>
    rw [hd, Option.map_none] at hp
    exact (bind_none (q := tail) hp).mono (by dsimp only [prepareEdgesCost]; omega)
  | some es =>
    let t : TreeCode := (labels, es)
    let l := bitEncode (es.map Prod.fst)
    let r := bitEncode (es.map Prod.snd)
    let ends := bitEncode (es.map Prod.fst ++ es.map Prod.snd)
    let U := update (setTwo S (k 6) (k 7) l r) (k 27) []
    let V := update U (k 28) ends
    let Target := preparedEdgesStore k S es
    have hP : Works P (16 * L + 3) S (some ((), U)) := by
      rw [hd, Option.map_some] at hp
      exact hp
    have hU {i : Fin 29} (h₆ : i ≠ 6) (h₇ : i ≠ 7) (h₂₇ : i ≠ 27) : U (k i) = S (k i) := by
      simp only [U, setTwo, update_of_ne (k.injective.ne h₆), update_of_ne (k.injective.ne h₇),
        update_of_ne (k.injective.ne h₂₇)]
    have hU6 : U (k 6) = l := by
      simp only [U, setTwo, update_of_ne (k.injective.ne (by decide : (6 : Fin 29) ≠ 27)),
        update_of_ne (k.injective.ne (by decide : (6 : Fin 29) ≠ 7)), update_self]
    have hU7 : U (k 7) = r := by
      simp only [U, setTwo, update_of_ne (k.injective.ne (by decide : (7 : Fin 29) ≠ 27)),
        update_self]
    have hUe (i : Fin 29) (h₆ : i ≠ 6) (h₇ : i ≠ 7) (h₂₇ : i ≠ 27) (h₁₉ : i ≠ 19) :
        U (k i) = [] := (hU h₆ h₇ h₂₇).trans (he i h₁₉ h₂₇)
    have hq := stackJoinEndpointColumns_run kb U t hU6 hU7
      (hUe 28 (by decide) (by decide) (by decide) (by decide))
      (hUe 16 (by decide) (by decide) (by decide) (by decide))
    change Works Q (2 * (U (k 7)).length + 2 + (2 * (U (k 6)).length + 2)) U (some ((), V)) at hq
    have hLen : l.length + r.length ≤ 4 * L := ListNatPair.projection_length_le hd
    have hQ : Works Q (8 * L + 4) U (some ((), V)) := by
      apply hq.mono
      rw [hU6, hU7]
      omega
    have hV {i : Fin 29} (hi : i ≠ 28) : V (k i) = U (k i) :=
      update_of_ne (k.injective.ne hi) _ _
    have hE (j : Fin 27) (h₆ : j ≠ 6) (h₇ : j ≠ 7) (h₁₉ : j ≠ 19) : V (kc j) = [] := by
      let i : Fin 29 := Fin.castLE (by decide : 27 ≤ 29) j
      have hlt : i.val < 27 := j.isLt
      have h27 : i ≠ 27 := by intro H; rw [H] at hlt; omega
      have h28 : i ≠ 28 := by intro H; rw [H] at hlt; omega
      have h6 : i ≠ 6 := fun H => h₆ (Fin.ext (congrArg (fun x : Fin 29 => x.val) H))
      have h7 : i ≠ 7 := fun H => h₇ (Fin.ext (congrArg (fun x : Fin 29 => x.val) H))
      have h19 : i ≠ 19 := fun H => h₁₉ (Fin.ext (congrArg (fun x : Fin 29 => x.val) H))
      exact (hV h28).trans (hUe i h6 h7 h27 h19)
    have hV6 : V (k 6) = l := (hV (by decide)).trans hU6
    have hV7 : V (k 7) = r := (hV (by decide)).trans hU7
    have hV19 : V (k 19) = S (k 19) :=
      (hV (by decide)).trans (hU (by decide) (by decide) (by decide))
    have hr := stackSimpleEdges_run kc V t hV6 hV7 (hV19.trans hn) hE
    have hRestore : setTwo V (k 6) (k 7) [] [] = setTwo S (k 27) (k 28) [] ends := by
      funext i
      by_cases h7 : i = k 7
      · subst i
        simp only [setTwo, update_self,
          update_of_ne (k.injective.ne (by decide : (7 : Fin 29) ≠ 28)),
          update_of_ne (k.injective.ne (by decide : (7 : Fin 29) ≠ 27)),
          he 7 (by decide) (by decide)]
      by_cases h6 : i = k 6
      · subst i
        simp only [setTwo, update_of_ne h7, update_self,
          update_of_ne (k.injective.ne (by decide : (6 : Fin 29) ≠ 28)),
          update_of_ne (k.injective.ne (by decide : (6 : Fin 29) ≠ 27)),
          he 6 (by decide) (by decide)]
      by_cases h28 : i = k 28
      · subst i
        simp only [V, setTwo, update_of_ne h6, update_of_ne h7, update_self]
      by_cases h27 : i = k 27
      · subst i
        simp only [V, U, setTwo, update_of_ne h28, update_of_ne h6, update_of_ne h7, update_self]
      simp only [V, U, setTwo, update_of_ne h28, update_of_ne h27, update_of_ne h6, update_of_ne h7]
    change Works R (simpleEdgeScanCost ((V (k 6)).length + (V (k 7)).length + (V (k 19)).length)) V
      (if SimpleEdgeList t then some ((), update (setTwo V (k 6) (k 7) [] []) (k 2)
        (bitEncode (t.2.map undirectedEdgeKey))) else none) at hr
    rw [hRestore, hV6, hV7, hV19] at hr
    have hR : Works R (simpleEdgeScanCost (4 * L + N)) V
        (if SimpleEdgeList t then some ((), Target) else none) := by
      apply hr.mono
      have hTotal : l.length + r.length + N ≤ 4 * L + N := by omega
      unfold simpleEdgeScanCost edgeKeyScanCost
      gcongr
    exact bind_some (q := tail) hP (bind_some (q := fun _ : Unit => R) hQ hR)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
