/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackDistinctKeys
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds

/-!
# Check the original RF simple edge-list predicate with a stack program

Run the endpoint scan on disposable copies of the canonical columns. Then
build the canonical key list and reject duplicates in either orientation.
Acceptance is exactly the original `SimpleEdgeList` predicate. The verified
key table remains on a stack for the subsequent adjacency checks.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding (decoded_list_length_le)
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **The first seventeen stacks hold the original columns and the key-check workspace.**

Source: derived here. -/
def edgeKeyCheckStacks (k : Fin 27 ↪ K) : Fin 17 ↪ K where
  toFun i := k (Fin.castLE (by decide : 17 ≤ 27) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 27 => j.val) (k.injective h))

/-- **Use the last ten stacks to check endpoint bounds.**

Source: derived here. -/
def endpointCheckStacks (k : Fin 27 ↪ K) : Fin 10 ↪ K where
  toFun i := k ⟨17 + i.val, by omega⟩
  inj' := by
    intro a b h
    have he := congrArg (fun j : Fin 27 => j.val) (k.injective h)
    change 17 + a.val = 17 + b.val at he
    exact Fin.ext (by omega)

/-- **Check all original simple edge-list conditions.** The vertex count is on stack 19,
the input columns on 6–7, and the canonical edge table is returned on stack 2.

Source: derived here. -/
noncomputable def stackSimpleEdges (k : Fin 27 ↪ K) : Program K Unit :=
  bind (copy (k 6) (k 24) (k 16)) fun _ =>
    bind (copy (k 7) (k 25) (k 16)) fun _ =>
      bind (endpointsScan (endpointCheckStacks k)) fun _ =>
        stackDistinctEdgeKeys (edgeKeyCheckStacks k)

/-- **The polynomial cost of the complete simple edge-list subprogram.** `B` is the sum of
the column and vertex-count bit lengths, not a decoded numeric value.

Source: derived here. -/
def simpleEdgeScanCost (B : ℕ) : ℕ :=
  2 * B + 4 + ((B + 1) * (8 * B + 16) +
    ((B + 1) * (10 * B + 20) + (2 * B + 1) + (4 * B + 2) + edgeKeyScanCost (2 * B)))

private theorem edgeKeyScanCost_le {a b : ℕ} (h : a ≤ b) :
    edgeKeyScanCost a ≤ edgeKeyScanCost b := by
  unfold edgeKeyScanCost
  exact Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega))

open Classical in
/-- **The actual simple edge-list machine and its exact correctness contract.** The canonical
columns supplied by the pair-list parser and the binary vertex count are tied to the exact
encoding of the original `TreeCode`.

Source: derived here. -/
theorem stackSimpleEdges_run (k : Fin 27 ↪ K) (S : Store K) (t : TreeCode)
    (hl : S (k 6) = bitEncode (t.2.map Prod.fst))
    (hr : S (k 7) = bitEncode (t.2.map Prod.snd)) (hn : S (k 19) = encodeNat t.1.length)
    (he : ∀ i : Fin 27, i ≠ 6 → i ≠ 7 → i ≠ 19 → S (k i) = []) :
    let B := (S (k 6)).length + (S (k 7)).length + (S (k 19)).length
    Works (stackSimpleEdges k) (simpleEdgeScanCost B) S
      (if SimpleEdgeList t then some ((), update (setTwo S (k 6) (k 7) [] []) (k 2)
        (bitEncode (t.2.map undirectedEdgeKey))) else none) := by
  let a := k 6
  let b := k 7
  let l := k 24
  let r := k 25
  let tmp := k 16
  let n := k 19
  let S₁ := update S l (S a)
  let T := update S₁ r (S b)
  let P := copy a l tmp
  let Q := copy b r tmp
  let E := endpointsScan (endpointCheckStacks k)
  let D := stackDistinctEdgeKeys (edgeKeyCheckStacks k)
  let A := (S a).length + (S b).length
  let B := A + (S n).length
  let R := update (setTwo S a b [] []) (k 2) (bitEncode (t.2.map undirectedEdgeKey))
  have hS₁ {i : Fin 27} (hi : i ≠ 24) : S₁ (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hT {i : Fin 27} (hi : i ≠ 25) : T (k i) = S₁ (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have ht : S tmp = [] := he _ (by decide) (by decide) (by decide)
  have hl0 : S l = [] := he _ (by decide) (by decide) (by decide)
  have hr0 : S r = [] := he _ (by decide) (by decide) (by decide)
  have hP : Works P (2 * (S a).length + 2) S (some ((), S₁)) := by
    have h := copy_run a l tmp (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) S ht
    simpa only [hl0, List.append_nil] using h
  have hQ : Works Q (2 * (S b).length + 2) S₁ (some ((), T)) := by
    have hS₁b : S₁ b = S b := hS₁ (by decide)
    have hS₁r : S₁ r = [] := (hS₁ (by decide)).trans hr0
    have h := copy_run b r tmp (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) S₁ ((hS₁ (by decide)).trans ht)
    simpa only [hS₁b, hS₁r, List.append_nil] using h
  have hlT : T l = S a := (hT (by decide)).trans (update_self _ _ _)
  have hrT : T r = S b := update_self _ _ _
  have hnT : T n = S n := (hT (by decide)).trans (hS₁ (by decide))
  have hEndpoint (i : Fin 10) (h2 : i ≠ 2) (h7 : i ≠ 7) (h8 : i ≠ 8) :
      T (endpointCheckStacks k i) = [] := by
    let j : Fin 27 := ⟨17 + i.val, by omega⟩
    have hne (m : Fin 27) (hm : m.val < 17) : j ≠ m := by
      intro h
      have hh := congrArg (fun y : Fin 27 => y.val) h
      change 17 + i.val = m.val at hh
      omega
    have hoff (m : Fin 10) (hm : i ≠ m) : j ≠ ⟨17 + m.val, by omega⟩ := by
      intro h
      have hh := congrArg (fun y : Fin 27 => y.val) h
      change 17 + i.val = 17 + m.val at hh
      exact hm (Fin.ext (by omega))
    change T (k j) = []
    exact (hT (hoff 8 h8)).trans ((hS₁ (hoff 7 h7)).trans
      (he j (hne 6 (by decide)) (hne 7 (by decide)) (hoff 2 h2)))
  have hE := endpointsScan_run (endpointCheckStacks k) T t.1.length t.2
    (hlT.trans hl) (hrT.trans hr) (hnT.trans hn) hEndpoint
  change Works E ((t.2.length + 1) *
      (8 * (T l).length + 3 * (T r).length + 6 * (T n).length + 16)) T
    (if EndpointsInRange t.1.length t.2 then some ((), setTwo T l r [] []) else none) at hE
  have hstate : setTwo T l r [] [] = S := by
    have hlr : l ≠ r := k.injective.ne (by decide)
    funext j
    by_cases hr : j = r
    · subst j
      simp only [setTwo, update_self, hr0]
    by_cases hl : j = l
    · subst j
      simp only [setTwo, update_of_ne hlr, update_self, hl0]
    simp only [T, S₁, setTwo, update_of_ne hr, update_of_ne hl]
  rw [hlT, hrT, hnT, hstate] at hE
  have hKeys (i : Fin 17) (h6 : i ≠ 6) (h7 : i ≠ 7) : S (edgeKeyCheckStacks k i) = [] := by
    let j : Fin 27 := Fin.castLE (by decide : 17 ≤ 27) i
    have h₆ : j ≠ 6 := fun h => h6 (Fin.ext (congrArg (fun y : Fin 27 => y.val) h))
    have h₇ : j ≠ 7 := fun h => h7 (Fin.ext (congrArg (fun y : Fin 27 => y.val) h))
    have h₁₉ : j ≠ 19 := by
      intro h
      have hh := congrArg (fun y : Fin 27 => y.val) h
      have hi := i.isLt
      change i.val = 19 at hh
      omega
    exact he j h₆ h₇ h₁₉
  have hD := stackDistinctEdgeKeys_run (edgeKeyCheckStacks k) S t.2 hl hr hKeys
  change Works D
      ((t.2.length + 1) * (10 * A + 20) + (2 * A + 1) + (4 * A + 2) + edgeKeyScanCost (2 * A)) S
      (if (t.2.map undirectedEdgeKey).Nodup then some ((), R) else none) at hD
  have hLen : t.2.length ≤ (S a).length := by
    have h := decoded_list_length_le (bitDecode_bitEncode (t.2.map Prod.fst))
    rw [List.length_map, ← hl] at h
    exact h
  have hLenB : t.2.length + 1 ≤ B + 1 := by dsimp [B, A]; omega
  have heB : (t.2.length + 1) * (8 * (S a).length + 3 * (S b).length + 6 * (S n).length + 16) ≤
      (B + 1) * (8 * B + 16) := Nat.mul_le_mul hLenB (by dsimp [B, A]; omega)
  have hAB : A ≤ B := by dsimp [B]; omega
  have hdB : (t.2.length + 1) * (10 * A + 20) + (2 * A + 1) + (4 * A + 2) +
        edgeKeyScanCost (2 * A) ≤
      (B + 1) * (10 * B + 20) + (2 * B + 1) + (4 * B + 2) + edgeKeyScanCost (2 * B) := by
    have h₀ := Nat.mul_le_mul hLenB (show 10 * A + 20 ≤ 10 * B + 20 from by omega)
    have h₁ := edgeKeyScanCost_le (show 2 * A ≤ 2 * B from by omega)
    omega
  have hCost : 2 * (S a).length + 2 + (2 * (S b).length + 2 +
      ((t.2.length + 1) * (8 * (S a).length + 3 * (S b).length + 6 * (S n).length + 16) +
        ((t.2.length + 1) * (10 * A + 20) + (2 * A + 1) + (4 * A + 2) +
          edgeKeyScanCost (2 * A)))) ≤ simpleEdgeScanCost B := by
    unfold simpleEdgeScanCost
    have hCopies : 2 * (S a).length + 2 * (S b).length ≤ 2 * B := by dsimp [B, A]; omega
    omega
  change Works (bind P (fun _ => bind Q (fun _ => bind E (fun _ => D)))) (simpleEdgeScanCost B) S _
  by_cases hRange : EndpointsInRange t.1.length t.2
  · rw [ite_eq_left hRange] at hE
    have h := bind_some (q := fun _ : Unit => bind Q fun _ => bind E fun _ => D) hP
      (bind_some (q := fun _ : Unit => bind E fun _ => D) hQ
        (bind_some (q := fun _ : Unit => D) hE hD))
    have hh := (simpleEdgeList_iff_distinct_keys t).trans (and_iff_right hRange)
    simpa only [hh] using h.mono hCost
  · rw [ite_eq_right hRange] at hE
    have h := bind_some (q := fun _ : Unit => bind Q fun _ => bind E fun _ => D) hP
      (bind_some (q := fun _ : Unit => bind E fun _ => D) hQ
        (bind_none (q := fun _ : Unit => D) hE))
    have hh : ¬ SimpleEdgeList t := fun ht => hRange ((simpleEdgeList_iff_distinct_keys t).mp ht).1
    have hbound :=
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right _ _) _) _).trans hCost
    simpa only [ite_eq_right hh] using h.mono hbound

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
